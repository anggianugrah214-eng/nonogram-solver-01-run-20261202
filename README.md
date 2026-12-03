# Nonogram Solver

[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

A nonogram (paint-by-numbers) solver written for make.fun's "Build the best
nonogram solver, 2 December 2026" bounty.

Method: exact line solving by forward/backward DP (every placement of a
line's blocks weighed, cells every placement agrees on forced), propagated to
a fixed point over dirty lines only, then probing (each unknown cell tried
both ways; a value that contradicts is ruled out, cells both trials agree on
are kept), then depth-first search branching on whole line placements (the
line with the fewest placements first). Work is budgeted by counting line
solves, never by the wall clock, so two runs write the same bytes.

Run it with Node 22:

```sh
node main.ts
```

It reads `/input/<id>/puzzle.txt` for every instance (`$MAKEFUN_INPUT_DIR`
overrides) and writes `/output/<id>/solution.txt`
(`$MAKEFUN_OUTPUT_DIR` overrides).

On the kit's practice set it scores 600,000 of 1,000,000 (6 of 10 puzzles
solved, all six exactly) in about 22 seconds — the house baseline line-guess
scores 200,000 on the same set. The four 60–70 puzzles are deliberately
given a capped budget: on the practice set they consume millions of line
solves without solving, so the budget fails fast there and keeps the whole
set inside the 60-second wall.
