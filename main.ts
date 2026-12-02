// Nonogram solver: exact line solving (dynamic programming over block
// placements) + propagation to a fixed point + full probing + deterministic
// backtracking search, all bounded by fixed work budgets (never the wall
// clock, so two runs write identical bytes). Node 22, erasable TypeScript,
// no dependencies.
//
// Input:  /input/<id>/puzzle.txt  (or MAKEFUN_INPUT_DIR)
// Output: /output/<id>/solution.txt (or MAKEFUN_OUTPUT_DIR)
// puzzle.txt: "<width> <height>", then one clue line per row, then one per
// column; clue "0" means no filled blocks. solution.txt: one line per row
// of '#' (filled) / '.' (empty).

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// Fixed work budgets per puzzle. Deterministic: counts of search nodes,
// probe trials and line solves, never elapsed time.
const MAX_SEARCH_NODES = 1000;
const MAX_LINE_SOLVES = 20000000;
const MAX_PROBE_ROUNDS = 60;

const UNKNOWN = -1;
const EMPTY = 0;
const FILLED = 1;

function parseClue(text: string): number[] {
  const t = text.trim();
  if (t === '' || t === '0') return [];
  return t.split(/\s+/).map(Number);
}

type PropStatus = 'ok' | 'solved' | 'bad' | 'budget';

class Puzzle {
  w: number;
  h: number;
  rowClues: number[][];
  colClues: number[][];
  grid: Int8Array; // h * w, row-major, -1 / 0 / 1
  unknown = 0;
  nodes = 0;
  lineSolves = 0;
  probeTrials = 0;
  // Scratch buffers for the line solver, sized for the largest line
  // (70 cells, at most 35 blocks). Reused, never reallocated.
  private sF = new Uint8Array(71 * 36);
  private sB = new Uint8Array(71 * 36);
  private sCF = new Float64Array(71 * 36);
  private sCB = new Float64Array(71 * 36);
  private sBad = new Int32Array(71);
  private sCanF = new Uint8Array(70);
  private sCanE = new Uint8Array(70);
  private lineBuf = new Int8Array(70);
  private changed: Array<[number, number]> = [];
  private queue: number[] = [];
  private inQueue = new Uint8Array(140);

  constructor(w: number, h: number, rowClues: number[][], colClues: number[][]) {
    this.w = w;
    this.h = h;
    this.rowClues = rowClues;
    this.colClues = colClues;
    this.grid = new Int8Array(w * h).fill(UNKNOWN);
    this.unknown = w * h;
  }

  unknownCount(): number {
    return this.unknown;
  }

  private recount(): void {
    let c = 0;
    for (let i = 0; i < this.grid.length; i++) if (this.grid[i] === UNKNOWN) c++;
    this.unknown = c;
  }

  // Solve one line in place. cells holds -1 (unknown), 0 (empty) or 1
  // (filled). Returns 1 if any cell was decided, 0 if nothing changed,
  // -1 on contradiction (no placement of the clue fits the known cells).
  solveLine(cells: Int8Array, clue: number[]): number {
    const n = cells.length;
    const k = clue.length;
    const W = 36;
    const F = this.sF;
    const B = this.sB;
    const badF = this.sBad;
    badF[0] = 0;
    for (let i = 0; i < n; i++) badF[i + 1] = badF[i] + (cells[i] === EMPTY ? 1 : 0);

    // F[i * W + j]: the first j blocks fit inside cells 0..i-1.
    F[0] = 1;
    for (let i = 1; i <= n; i++) {
      F[i * W] = cells[i - 1] !== FILLED && F[(i - 1) * W] === 1 ? 1 : 0;
      for (let j = 1; j <= k; j++) {
        let ok = 0;
        if (cells[i - 1] !== FILLED && F[(i - 1) * W + j] === 1) ok = 1;
        if (ok === 0) {
          const b = clue[j - 1]!;
          const s = i - b;
          if (s >= 0 && badF[i] - badF[s] === 0) {
            if (s === 0) {
              if (j === 1) ok = 1;
            } else if (cells[s - 1] !== FILLED && F[(s - 1) * W + j - 1] === 1) {
              ok = 1;
            }
          }
        }
        F[i * W + j] = ok;
      }
    }
    if (F[n * W + k] !== 1) return -1;

    // B[i * W + j]: the last j blocks fit inside cells i..n-1.
    B[n * W] = 1;
    for (let i = n - 1; i >= 0; i--) {
      B[i * W] = cells[i] !== FILLED && B[(i + 1) * W] === 1 ? 1 : 0;
      for (let j = 1; j <= k; j++) {
        let ok = 0;
        if (cells[i] !== FILLED && B[(i + 1) * W + j] === 1) ok = 1;
        if (ok === 0) {
          const b = clue[k - j]!;
          const e = i + b;
          if (e <= n && badF[e] - badF[i] === 0) {
            if (e === n) {
              if (j === 1) ok = 1;
            } else if (cells[e] !== FILLED && B[(e + 1) * W + j - 1] === 1) {
              ok = 1;
            }
          }
        }
        B[i * W + j] = ok;
      }
    }

    const canF = this.sCanF;
    const canE = this.sCanE;
    canF.fill(0, 0, n);
    canE.fill(0, 0, n);
    for (let i = 0; i < n; i++) {
      if (cells[i] === FILLED) continue;
      for (let j = 0; j <= k; j++) {
        if (F[i * W + j] === 1 && B[(i + 1) * W + k - j] === 1) {
          canE[i] = 1;
          break;
        }
      }
    }
    for (let j = 0; j < k; j++) {
      const b = clue[j]!;
      for (let s = 0; s + b <= n; s++) {
        if (badF[s + b] - badF[s] !== 0) continue;
        let before = 0;
        if (s === 0) before = j === 0 ? 1 : 0;
        else if (cells[s - 1] !== FILLED && F[(s - 1) * W + j] === 1) before = 1;
        if (before === 0) continue;
        const e = s + b;
        let after = 0;
        if (e === n) after = j === k - 1 ? 1 : 0;
        else if (cells[e] !== FILLED && B[(e + 1) * W + k - j - 1] === 1) after = 1;
        if (after === 0) continue;
        for (let i = s; i < e; i++) canF[i] = 1;
      }
    }

    let changed = 0;
    for (let i = 0; i < n; i++) {
      if (cells[i] !== UNKNOWN) continue;
      if (canF[i] === 0 && canE[i] === 0) return -1;
      if (canF[i] === 0) {
        cells[i] = EMPTY;
        changed = 1;
      } else if (canE[i] === 0) {
        cells[i] = FILLED;
        changed = 1;
      }
    }
    return changed;
  }

  readLine(line: number, buf: Int8Array): void {
    if (line < this.h) {
      const off = line * this.w;
      for (let i = 0; i < this.w; i++) buf[i] = this.grid[off + i]!;
    } else {
      const c = line - this.h;
      for (let r = 0; r < this.h; r++) buf[r] = this.grid[r * this.w + c]!;
    }
  }

  // Write buf back into line `line`, recording changed cells.
  writeLine(line: number, buf: Int8Array): void {
    const changed = this.changed;
    if (line < this.h) {
      const off = line * this.w;
      for (let i = 0; i < this.w; i++) {
        if (this.grid[off + i] !== buf[i]!) {
          if (this.grid[off + i] === UNKNOWN) this.unknown--;
          this.grid[off + i] = buf[i]!;
          changed.push([line, i]);
        }
      }
    } else {
      const c = line - this.h;
      for (let r = 0; r < this.h; r++) {
        if (this.grid[r * this.w + c] !== buf[r]!) {
          if (this.grid[r * this.w + c] === UNKNOWN) this.unknown--;
          this.grid[r * this.w + c] = buf[r]!;
          changed.push([r, c]);
        }
      }
    }
  }

  allLines(): number[] {
    const all: number[] = [];
    for (let i = 0; i < this.h + this.w; i++) all.push(i);
    return all;
  }

  // Propagate line solving to a fixed point, starting from `seed` lines.
  propagate(seed: number[]): PropStatus {
    const total = this.h + this.w;
    const inQueue = this.inQueue;
    inQueue.fill(0, 0, total);
    const queue = this.queue;
    queue.length = 0;
    for (const l of seed) {
      if (inQueue[l] === 0) {
        inQueue[l] = 1;
        queue.push(l);
      }
    }
    const buf = this.lineBuf;
    let head = 0;
    while (head < queue.length) {
      const line = queue[head++]!;
      inQueue[line] = 0;
      const len = line < this.h ? this.w : this.h;
      this.readLine(line, buf);
      this.lineSolves++;
      if (this.lineSolves > MAX_LINE_SOLVES) return 'budget';
      const clue = line < this.h ? this.rowClues[line]! : this.colClues[line - this.h]!;
      const sub = buf.subarray(0, len);
      const res = this.solveLine(sub, clue);
      if (res === -1) return 'bad';
      if (res === 1) {
        this.changed.length = 0;
        this.writeLine(line, sub);
        for (const [r, c] of this.changed) {
          const cross = line < this.h ? this.h + c : r;
          if (inQueue[cross] === 0) {
            inQueue[cross] = 1;
            queue.push(cross);
          }
        }
      }
    }
    return this.unknown === 0 ? 'solved' : 'ok';
  }

  // One full probing round: for every unknown cell, try both values with
  // propagation on a copy of the current grid. A value that contradicts
  // forces the other value; a trial that completes the grid is adopted.
  // Returns 'solved', 'progress' (cells were forced), 'none' (no cell
  // forced) or 'bad' (the grid itself is contradictory).
  probeRound(): PropStatus | 'progress' | 'none' {
    const base = this.grid.slice();
    const forced: Array<[number, number, number]> = [];
    for (let r = 0; r < this.h; r++) {
      for (let c = 0; c < this.w; c++) {
        const idx = r * this.w + c;
        if (base[idx] !== UNKNOWN) continue;
        let solvedGrid: Int8Array | null = null;
        let forcedVal = -1;
        for (const v of [FILLED, EMPTY]) {
          this.probeTrials++;
          this.grid.set(base);
          this.recount();
          this.grid[idx] = v;
          this.unknown--;
          const st = this.propagate([r, this.h + c]);
          if (st === 'solved') {
            solvedGrid = this.grid.slice();
            break;
          }
          if (st === 'bad') {
            forcedVal = 1 - v;
            break;
          }
          // 'ok' or 'budget': this value tells us nothing.
        }
        if (solvedGrid !== null) {
          this.grid.set(solvedGrid);
          this.unknown = 0;
          return 'solved';
        }
        if (forcedVal !== -1) forced.push([r, c, forcedVal]);
      }
    }
    this.grid.set(base);
    this.recount();
    if (forced.length === 0) return 'none';
    for (const [r, c, v] of forced) { this.grid[r * this.w + c] = v; this.unknown--; }
    const st = this.propagate(this.allLines());
    if (st === 'solved') return 'solved';
    if (st === 'bad') return 'bad';
    return 'progress';
  }

  // Count placements of a line (capped at CAP) and, for every cell, how
  // many of them fill it. Counts follow the same recurrences as the
  // boolean tables in solveLine, but summed. Fills `fill` (length n) with
  // the filled-placement count per cell; returns the total placement count.
  lineFillCounts(cells: Int8Array, clue: number[], fill: Float64Array): number {
    const CAP = 1e9;
    const n = cells.length;
    const k = clue.length;
    const W = 36;
    const CF = this.sCF;
    const CB = this.sCB;
    const badF = this.sBad;
    badF[0] = 0;
    for (let i = 0; i < n; i++) badF[i + 1] = badF[i] + (cells[i] === EMPTY ? 1 : 0);
    CF[0] = 1;
    for (let i = 1; i <= n; i++) {
      CF[i * W] = cells[i - 1] !== FILLED ? CF[(i - 1) * W] : 0;
      for (let j = 1; j <= k; j++) {
        let v = 0;
        if (cells[i - 1] !== FILLED) v += CF[(i - 1) * W + j];
        const b = clue[j - 1]!;
        const s = i - b;
        if (s >= 0 && badF[i] - badF[s] === 0) {
          if (s === 0) {
            if (j === 1) v += 1;
          } else if (cells[s - 1] !== FILLED) v += CF[(s - 1) * W + j - 1];
        }
        CF[i * W + j] = v > CAP ? CAP : v;
      }
    }
    const total = CF[n * W + k]!;
    if (total === 0) return 0;
    CB[n * W] = 1;
    for (let i = n - 1; i >= 0; i--) {
      CB[i * W] = cells[i] !== FILLED ? CB[(i + 1) * W] : 0;
      for (let j = 1; j <= k; j++) {
        let v = 0;
        if (cells[i] !== FILLED) v += CB[(i + 1) * W + j];
        const b = clue[k - j]!;
        const e = i + b;
        if (e <= n && badF[e] - badF[i] === 0) {
          if (e === n) {
            if (j === 1) v += 1;
          } else if (cells[e] !== FILLED) v += CB[(e + 1) * W + j - 1];
        }
        CB[i * W + j] = v > CAP ? CAP : v;
      }
    }
    fill.fill(0, 0, n);
    for (let j = 0; j < k; j++) {
      const b = clue[j]!;
      for (let s = 0; s + b <= n; s++) {
        if (badF[s + b] - badF[s] !== 0) continue;
        let before = 0;
        if (s === 0) before = j === 0 ? 1 : 0;
        else if (cells[s - 1] !== FILLED) before = CF[(s - 1) * W + j]!;
        if (before === 0) continue;
        const e = s + b;
        let after = 0;
        if (e === n) after = j === k - 1 ? 1 : 0;
        else if (cells[e] !== FILLED) after = CB[(e + 1) * W + k - j - 1]!;
        if (after === 0) continue;
        const wgt = Math.min(before * after, CAP);
        for (let i = s; i < e; i++) {
          fill[i] = Math.min(fill[i]! + wgt, CAP);
        }
      }
    }
    return total;
  }

  // Pick a branching cell and the value to try first: the unknown cell
  // whose fill ratio is closest to even in the row or column with the
  // fewest unknown cells (ties: lowest line index, rows first). A near-even
  // cell splits the remaining search most evenly, whichever value it takes.
  pickCell(): [number, number, number] {
    let bestLine = -1;
    let bestCount = Infinity;
    for (let r = 0; r < this.h; r++) {
      let c = 0;
      for (let i = 0; i < this.w; i++) if (this.grid[r * this.w + i] === UNKNOWN) c++;
      if (c > 0 && c < bestCount) {
        bestCount = c;
        bestLine = r;
      }
    }
    for (let col = 0; col < this.w; col++) {
      let c = 0;
      for (let r = 0; r < this.h; r++) if (this.grid[r * this.w + col] === UNKNOWN) c++;
      if (c > 0 && c < bestCount) {
        bestCount = c;
        bestLine = this.h + col;
      }
    }
    const len = bestLine < this.h ? this.w : this.h;
    this.readLine(bestLine, this.lineBuf);
    const clue = bestLine < this.h ? this.rowClues[bestLine]! : this.colClues[bestLine - this.h]!;
    const fill = new Float64Array(len);
    const total = this.lineFillCounts(this.lineBuf.subarray(0, len), clue, fill);
    let bestIdx = -1;
    let bestScore = Infinity;
    let bestFirst = FILLED;
    for (let i = 0; i < len; i++) {
      if (this.lineBuf[i] !== UNKNOWN) continue;
      const ratio = total > 0 ? fill[i]! / total : 0.5;
      const score = Math.abs(ratio - 0.5);
      if (score < bestScore) {
        bestScore = score;
        bestIdx = i;
        bestFirst = ratio >= 0.5 ? FILLED : EMPTY;
      }
    }
    if (bestLine < this.h) return [bestLine, bestIdx, bestFirst];
    return [bestIdx, bestLine - this.h, bestFirst];
  }

  // Depth-first search with propagation at each node. Returns true when a
  // complete grid satisfying every clue is found.
  search(): boolean {
    this.nodes++;
    if (this.nodes > MAX_SEARCH_NODES) return false;
    const [br, bc, first] = this.pickCell();
    const snap = this.grid.slice();
    for (const v of [first, 1 - first]) {
      this.grid[br * this.w + bc] = v;
      this.unknown--;
      const st = this.propagate([br, this.h + bc]);
      if (st === 'solved') return true;
      if (st === 'ok' && this.search()) return true;
      this.grid.set(snap);
      this.recount();
    }
    return false;
  }

  solve(): void {
    const st = this.propagate(this.allLines());
    if (st === 'solved') return;
    if (st !== 'ok') return; // 'bad' or 'budget': fall through to fallback
    // Probing cracks the small and medium puzzles fast; on the large ones
    // it finds almost nothing, so skip it there.
    if (this.unknown < 2000) {
      for (let round = 0; round < MAX_PROBE_ROUNDS; round++) {
        const pr = this.probeRound();
        if (pr === 'solved') return;
        if (pr === 'bad') return;
        if (pr === 'none') break;
      }
    }
    if (this.unknown > 0) this.search();
    // Whatever remains unsolved is written as-is below ('.' for unknown):
    // a well-formed grid is always produced, even when a work budget runs
    // out.
  }

  toText(): string {
    const lines: string[] = [];
    for (let r = 0; r < this.h; r++) {
      let s = '';
      for (let c = 0; c < this.w; c++) {
        s += this.grid[r * this.w + c] === FILLED ? '#' : '.';
      }
      lines.push(s);
    }
    return lines.join('\n') + '\n';
  }
}

function solveInstance(id: string): void {
  const text = readFileSync(join(INPUT_DIR, id, 'puzzle.txt'), 'utf8');
  const lines = text.split('\n');
  const [w, h] = lines[0]!.trim().split(/\s+/).map(Number);
  const rowClues: number[][] = [];
  for (let r = 0; r < h!; r++) rowClues.push(parseClue(lines[1 + r] ?? '0'));
  const colClues: number[][] = [];
  for (let c = 0; c < w!; c++) colClues.push(parseClue(lines[1 + h! + c] ?? '0'));
  const puzzle = new Puzzle(w!, h!, rowClues, colClues);
  puzzle.solve();
  mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
  writeFileSync(join(OUTPUT_DIR, id, 'solution.txt'), puzzle.toText(), 'utf8');
}

for (const id of readdirSync(INPUT_DIR).sort()) {
  solveInstance(id);
}
