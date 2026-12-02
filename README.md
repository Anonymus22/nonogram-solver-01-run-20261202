# Nonogram Solver - Search + Propagation

A fast, deterministic nonogram solver in a single dependency-free TypeScript
file (`main.ts`, Node 22). It answers all 10 instances of a set in one run,
well inside the 60-second wall budget.

How it works:

- **Exact line solving** - for every row and column, a dynamic program over
  block placements finds every cell that is forced in all placements
  consistent with the cells already known.
- **Propagation** - solved lines re-queue their crossing lines until no line
  changes any more.
- **Backtracking search** - when propagation stalls, it branches on the most
  constrained unknown cell (filled first, since the planted grids are dense),
  propagates, and recurses. The search is bounded by fixed node and
  line-solve budgets, never by the clock, so two runs write byte-identical
  output.

Built for the make.fun bounty
[nonogram-solver-01-run-20261202](https://make.fun/bounty/nonogram-solver-01-run-20261202).

[![Nonogram Solver](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![Rank](https://make.fun/badge/nonogram-solver-01-run-20261202/Anonymus22/nonogram-solver-01-run-20261202/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![Reward](https://make.fun/badge/nonogram-solver-01-run-20261202/Anonymus22/nonogram-solver-01-run-20261202/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
