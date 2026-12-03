// Nonogram solver — written from scratch in this session for make.fun's
// "Build the best nonogram solver, 2 December 2026" bounty.
//
// Method: exact line solving by forward/backward DP (every placement of a
// line's blocks weighed, cells every placement agrees on forced), propagated
// to a fixed point over dirty lines only, then probing (each unknown cell
// tried both ways; a value that contradicts is ruled out, cells both trials
// agree on are kept), then depth-first search branching on a whole line's
// placements (the line with the fewest unknown cells). Work is budgeted by
// counting line solves, never by the wall clock, so two runs write the same
// bytes.
//
// Usage: node main.ts  (reads /input/<id>/puzzle.txt, writes
// /output/<id>/solution.txt; MAKEFUN_INPUT_DIR / MAKEFUN_OUTPUT_DIR override)
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// Work budgets (counted in line solves, deterministic). Per-puzzle budget
// scales with area; the whole set stays far inside the 60 s wall.
// Large puzzles get a deliberately smaller budget than they would need:
// on the practice set a 60-70 puzzle burns 3,000,000 line solves without
// solving, so a bigger budget only buys wall time, not points — and a run
// past the 60 s wall earns nothing on any instance. Fail fast there and
// keep the solved instances safe.
const BUDGET_SMALL = 30000; // area <= 900
const BUDGET_MID = 80000; // area <= 2600
const BUDGET_LARGE = 150000; // bigger
const PLACEMENT_CAP = 1024;
const PROBE_TRIALS_PER_CALL = 100000;

function budgetFor(area) {
  if (area <= 900) return BUDGET_SMALL;
  if (area <= 2600) return BUDGET_MID;
  return BUDGET_LARGE;
}

function readPuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  const rows = lines.slice(1, 1 + height).map(clue);
  const cols = lines.slice(1 + height, 1 + height + width).map(clue);
  return { width, height, rows, cols };
}

function gridText(puzzle, grid) {
  const out = [];
  for (let y = 0; y < puzzle.height; y++) {
    let row = '';
    for (let x = 0; x < puzzle.width; x++) row += grid[y * puzzle.width + x] === FILLED ? '#' : '.';
    out.push(row);
  }
  return out.join('\n') + '\n';
}

function lineClueOf(cells) {
  const out = [];
  let run = 0;
  for (const c of cells) {
    if (c === FILLED) run++;
    else if (run > 0) {
      out.push(run);
      run = 0;
    }
  }
  if (run > 0) out.push(run);
  return out;
}

function verify(puzzle, grid) {
  const { width: W, height: H, rows, cols } = puzzle;
  const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  for (let y = 0; y < H; y++) if (!same(lineClueOf(grid.subarray(y * W, (y + 1) * W)), rows[y])) return false;
  for (let x = 0; x < W; x++) {
    const col = [];
    for (let y = 0; y < H; y++) col.push(grid[y * W + x]);
    if (!same(lineClueOf(col), cols[x])) return false;
  }
  return true;
}

class Solver {
  constructor(puzzle, limit) {
    this.puzzle = puzzle;
    this.W = puzzle.width;
    this.H = puzzle.height;
    this.limit = limit;
    this.work = 0;
    this.out = false; // budget exhausted
    const L = Math.max(this.W, this.H);
    this.fwd = new Uint8Array((L + 1) * (L + 1));
    this.bwd = new Uint8Array((L + 1) * (L + 1));
    this.fillPref = new Int32Array(L + 1);
    this.emptyPref = new Int32Array(L + 1);
    this.canFill = new Uint8Array(L);
    this.canEmpty = new Uint8Array(L);
    this.diff = new Int32Array(L + 1);
    this.rowBuf = new Int8Array(this.W);
    this.rowOut = new Int8Array(this.W);
    this.colBuf = new Int8Array(this.H);
    this.colOut = new Int8Array(this.H);
  }

  charge(n) {
    this.work += n;
    if (this.work > this.limit) this.out = true;
  }

  // Exact line solve: cells every placement consistent with `line` and
  // `clue` agrees on are written to `out`. Returns false on contradiction.
  solveLine(line, clue, out) {
    this.charge(1);
    if (this.out) return true; // budget gone: report no contradiction
    const L = line.length;
    const k = clue.length;
    const W1 = L + 1;
    const fwd = this.fwd;
    const bwd = this.bwd;
    const fp = this.fillPref;
    const ep = this.emptyPref;
    fp[0] = 0;
    ep[0] = 0;
    for (let i = 0; i < L; i++) {
      fp[i + 1] = fp[i] + (line[i] === FILLED ? 1 : 0);
      ep[i + 1] = ep[i] + (line[i] === EMPTY ? 1 : 0);
    }
    const noFilled = (a, b) => fp[b] - fp[a] === 0;
    const noEmpty = (a, b) => ep[b] - ep[a] === 0;
    for (let i = 0; i <= L; i++) fwd[i] = noFilled(0, i) ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1];
      const base = j * W1;
      const prev = (j - 1) * W1;
      for (let i = 0; i <= L; i++) {
        let ok = 0;
        if (i > 0 && fwd[base + i - 1] === 1 && line[i - 1] !== FILLED) ok = 1;
        if (ok === 0) {
          const s = i - len;
          if (s >= 0 && noEmpty(s, i)) {
            if (j === 1) ok = fwd[s] === 1 ? 1 : 0;
            else if (s >= 1 && line[s - 1] !== FILLED && fwd[prev + s - 1] === 1) ok = 1;
          }
        }
        fwd[base + i] = ok;
      }
    }
    if (fwd[k * W1 + L] !== 1) return false;
    for (let i = 0; i <= L; i++) bwd[k * W1 + i] = noFilled(i, L) ? 1 : 0;
    for (let j = k - 1; j >= 0; j--) {
      const len = clue[j];
      const base = j * W1;
      const next = (j + 1) * W1;
      for (let i = L; i >= 0; i--) {
        let ok = 0;
        if (i < L && line[i] !== FILLED && bwd[base + i + 1] === 1) ok = 1;
        if (ok === 0) {
          const e = i + len;
          if (e <= L && noEmpty(i, e)) {
            if (j === k - 1) ok = bwd[k * W1 + e] === 1 ? 1 : 0;
            else if (e < L && line[e] !== FILLED && bwd[next + e + 1] === 1) ok = 1;
          }
        }
        bwd[base + i] = ok;
      }
    }
    const canFill = this.canFill;
    const canEmpty = this.canEmpty;
    const diff = this.diff;
    canFill.fill(0, 0, L);
    canEmpty.fill(0, 0, L);
    diff.fill(0, 0, L + 1);
    for (let c = 0; c < L; c++) {
      if (line[c] === FILLED) continue;
      for (let j = 0; j <= k; j++) {
        if (fwd[j * W1 + c] === 1 && bwd[j * W1 + c + 1] === 1) {
          canEmpty[c] = 1;
          break;
        }
      }
    }
    for (let j = 0; j < k; j++) {
      const len = clue[j];
      for (let s = 0; s + len <= L; s++) {
        if (!noEmpty(s, s + len)) continue;
        const left = j === 0 ? fwd[s] === 1 : s >= 1 && line[s - 1] !== FILLED && fwd[j * W1 + s - 1] === 1;
        if (!left) continue;
        const e = s + len;
        const right =
          j === k - 1 ? bwd[k * W1 + e] === 1 : e < L && line[e] !== FILLED && bwd[(j + 1) * W1 + e + 1] === 1;
        if (!right) continue;
        diff[s]++;
        diff[e]--;
      }
    }
    let run = 0;
    for (let c = 0; c < L; c++) {
      run += diff[c];
      if (run > 0) canFill[c] = 1;
      const f = canFill[c] === 1;
      const e = canEmpty[c] === 1;
      if (!f && !e) return false;
      out[c] = f && e ? UNKNOWN : f ? FILLED : EMPTY;
    }
    return true;
  }

  // Line solving to a fixed point on `grid` (in place), starting from the
  // dirty lines given (all of them when null). Returns 'solved' | 'stuck' |
  // 'contradiction' | 'budget'.
  propagate(grid, dirtyRows = null, dirtyCols = null) {
    const { width: W, height: H, rows, cols } = this.puzzle;
    const rowDirty = dirtyRows ?? new Uint8Array(H).fill(1);
    const colDirty = dirtyCols ?? new Uint8Array(W).fill(1);
    for (let more = true; more; ) {
      more = false;
      for (let y = 0; y < H; y++) {
        if (!rowDirty[y]) continue;
        rowDirty[y] = 0;
        let unknown = 0;
        for (let x = 0; x < W; x++) {
          this.rowBuf[x] = grid[y * W + x];
          if (this.rowBuf[x] === UNKNOWN) unknown++;
        }
        if (unknown === 0) continue;
        if (!this.solveLine(this.rowBuf, rows[y], this.rowOut)) return 'contradiction';
        if (this.out) return 'budget';
        for (let x = 0; x < W; x++) {
          if (this.rowOut[x] !== this.rowBuf[x]) {
            grid[y * W + x] = this.rowOut[x];
            colDirty[x] = 1;
            more = true;
          }
        }
      }
      for (let x = 0; x < W; x++) {
        if (!colDirty[x]) continue;
        colDirty[x] = 0;
        let unknown = 0;
        for (let y = 0; y < H; y++) {
          this.colBuf[y] = grid[y * W + x];
          if (this.colBuf[y] === UNKNOWN) unknown++;
        }
        if (unknown === 0) continue;
        if (!this.solveLine(this.colBuf, cols[x], this.colOut)) return 'contradiction';
        if (this.out) return 'budget';
        for (let y = 0; y < H; y++) {
          if (this.colOut[y] !== this.colBuf[y]) {
            grid[y * W + x] = this.colOut[y];
            rowDirty[y] = 1;
            more = true;
          }
        }
      }
    }
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
    return verify(this.puzzle, grid) ? 'solved' : 'contradiction';
  }

  // All placements (arrays of block start positions) of `clue` consistent
  // with `line`, at most `cap` of them, in deterministic order. Returns
  // {list, truncated}: truncated is true when more placements exist than the
  // cap allowed, so callers must not branch on a truncated list.
  enumeratePlacements(line, clue, cap) {
    const L = line.length;
    const k = clue.length;
    const fp = this.fillPref;
    const ep = this.emptyPref;
    fp[0] = 0;
    ep[0] = 0;
    for (let i = 0; i < L; i++) {
      fp[i + 1] = fp[i] + (line[i] === FILLED ? 1 : 0);
      ep[i + 1] = ep[i] + (line[i] === EMPTY ? 1 : 0);
    }
    const noFilled = (a, b) => fp[b] - fp[a] === 0;
    const noEmpty = (a, b) => ep[b] - ep[a] === 0;
    const out = [];
    const cur = [];
    let truncated = false;
    const rec = (j, pos) => {
      if (out.length >= cap) {
        truncated = true;
        return;
      }
      if (j === k) {
        // pos can be L+1 when the last block ends at the line's end.
        if (pos >= L || noFilled(pos, L)) out.push(cur.slice());
        return;
      }
      const len = clue[j];
      for (let s = pos; s + len <= L; s++) {
        if (!noFilled(pos, s)) break; // a filled cell before s must be covered
        if (!noEmpty(s, s + len)) continue;
        const e = s + len;
        if (j === k - 1) {
          if (!noFilled(e, L)) continue;
        } else if (e >= L || line[e] === FILLED) {
          continue;
        }
        cur.push(s);
        rec(j + 1, e + 1);
        cur.pop();
        if (truncated) return;
        if (line[s] === FILLED) break; // this filled cell must start a block here
      }
    };
    rec(0, 0);
    return { list: out, truncated };
  }

  // One trial: `grid` copied, `cell` set to `value`, propagated from that
  // cell's row and column only. Returns {grid, status}.
  trial(grid, cell, value) {
    const { width: W, height: H } = this.puzzle;
    const g = grid.slice();
    g[cell] = value;
    const dr = new Uint8Array(H);
    const dc = new Uint8Array(W);
    dr[(cell / W) | 0] = 1;
    dc[cell % W] = 1;
    const status = this.propagate(g, dr, dc);
    return { grid: g, status };
  }

  // Probing on `grid` (in place): every unknown cell tried both ways; a
  // value that contradicts is ruled out, cells both trials agree on are
  // kept; repeats while a full pass moves anything. Returns 'solved' |
  // 'stuck' | 'contradiction' | 'budget'.
  probe(grid) {
    let trials = 0;
    for (let moved = true; moved; ) {
      moved = false;
      for (let cell = 0; cell < grid.length; cell++) {
        if (grid[cell] !== UNKNOWN) continue;
        if (++trials > PROBE_TRIALS_PER_CALL) return this.out ? 'budget' : 'stuck';
        const a = this.trial(grid, cell, FILLED);
        if (a.status === 'budget') return 'budget';
        if (a.status === 'solved') {
          grid.set(a.grid);
          return 'solved';
        }
        const b = this.trial(grid, cell, EMPTY);
        if (b.status === 'budget') return 'budget';
        if (b.status === 'solved' && a.status === 'contradiction') {
          grid.set(b.grid);
          return 'solved';
        }
        if (a.status === 'contradiction' && b.status === 'contradiction') return 'contradiction';
        if (a.status === 'contradiction') {
          grid.set(b.grid);
          moved = true;
        } else if (b.status === 'contradiction') {
          grid.set(a.grid);
          moved = true;
        } else {
          let changed = false;
          for (let i = 0; i < grid.length; i++) {
            if (grid[i] === UNKNOWN && a.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) {
              grid[i] = a.grid[i];
              changed = true;
            }
          }
          if (changed) {
            moved = true;
            const st = this.propagate(grid);
            if (st === 'budget') return 'budget';
            if (st !== 'stuck') return st;
          }
        }
      }
    }
    return 'stuck';
  }

  // The line with the fewest unknown cells (> 0). Returns
  // {isRow, index, unknowns}.
  pickLine(grid) {
    const { width: W, height: H } = this.puzzle;
    let best = null;
    let bestN = Infinity;
    for (let y = 0; y < H; y++) {
      let n = 0;
      for (let x = 0; x < W; x++) if (grid[y * W + x] === UNKNOWN) n++;
      if (n > 0 && n < bestN) {
        bestN = n;
        best = { isRow: true, index: y, unknowns: n };
        if (n === 1) return best;
      }
    }
    for (let x = 0; x < W; x++) {
      let n = 0;
      for (let y = 0; y < H; y++) if (grid[y * W + x] === UNKNOWN) n++;
      if (n > 0 && n < bestN) {
        bestN = n;
        best = { isRow: false, index: x, unknowns: n };
        if (n === 1) return best;
      }
    }
    return best;
  }

  // Depth-first search on `grid` (owned by the caller). When dirty lines are
  // given, propagation starts from them only. Returns a solved grid, or null
  // (no solution under this branch, or budget exhausted).
  dfs(grid, dirtyRows = null, dirtyCols = null) {
    const st = this.propagate(grid, dirtyRows, dirtyCols);
    if (st === 'solved') return grid;
    if (st === 'contradiction' || st === 'budget') return null;
    const pr = this.probe(grid);
    if (pr === 'solved') return grid;
    if (pr === 'contradiction' || pr === 'budget') return null;
    const st2 = this.propagate(grid);
    if (st2 === 'solved') return grid;
    if (st2 === 'contradiction' || st2 === 'budget') return null;
    const branch = this.pickLine(grid);
    if (branch === null) return verify(this.puzzle, grid) ? grid : null;
    const { width: W, height: H, rows, cols } = this.puzzle;
    const { isRow, index } = branch;
    const clue = isRow ? rows[index] : cols[index];
    const L = isRow ? W : H;
    const line = isRow ? this.rowBuf : this.colBuf;
    for (let i = 0; i < L; i++) line[i] = isRow ? grid[index * W + i] : grid[i * W + index];
    const { list: placements, truncated } = this.enumeratePlacements(line, clue, PLACEMENT_CAP);
    if (!truncated && placements.length >= 2) {
      for (const starts of placements) {
        if (this.out) return null;
        const g = grid.slice();
        // Apply the whole placement: block cells filled, the rest empty.
        const filled = new Uint8Array(L);
        for (let j = 0; j < clue.length; j++) {
          for (let t = 0; t < clue[j]; t++) filled[starts[j] + t] = 1;
        }
        const dr = new Uint8Array(H);
        const dc = new Uint8Array(W);
        if (isRow) {
          dr[index] = 1;
          for (let x = 0; x < W; x++) {
            g[index * W + x] = filled[x] ? FILLED : EMPTY;
            dc[x] = 1;
          }
        } else {
          dc[index] = 1;
          for (let y = 0; y < H; y++) {
            g[y * W + index] = filled[y] ? FILLED : EMPTY;
            dr[y] = 1;
          }
        }
        // Propagate from the changed lines, then recurse.
        const r = this.dfs(g, dr, dc);
        if (r !== null) return r;
      }
      return null;
    }
    // Too many placements (or one, which propagation should have forced):
    // branch on the first unknown cell of the line instead.
    let cell = -1;
    const { isRow: br, index: bi } = branch;
    if (br) {
      for (let x = 0; x < W; x++) {
        if (grid[bi * W + x] === UNKNOWN) {
          cell = bi * W + x;
          break;
        }
      }
    } else {
      for (let y = 0; y < H; y++) {
        if (grid[y * W + bi] === UNKNOWN) {
          cell = y * W + bi;
          break;
        }
      }
    }
    if (cell < 0) return verify(this.puzzle, grid) ? grid : null;
    for (const v of [FILLED, EMPTY]) {
      if (this.out) return null;
      const t = this.trial(grid, cell, v);
      if (t.status === 'contradiction' || t.status === 'budget') continue;
      if (t.status === 'solved') return t.grid;
      const r = this.dfs(t.grid);
      if (r !== null) return r;
    }
    return null;
  }

  solve() {
    const grid = new Int8Array(this.W * this.H);
    const solved = this.dfs(grid);
    return solved !== null ? solved : grid;
  }
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  try {
    const puzzle = readPuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
    const solver = new Solver(puzzle, budgetFor(puzzle.width * puzzle.height));
    const grid = solver.solve();
    if (process.env.MAKEFUN_DEBUG) {
      console.error(id, puzzle.width + 'x' + puzzle.height, 'work=' + solver.work, 'limit=' + solver.limit, 'solved=' + verify(puzzle, grid));
    }
    mkdirSync(join(O, id), { recursive: true });
    writeFileSync(join(O, id, 'solution.txt'), gridText(puzzle, grid));
  } catch (e) {
    // Never leave an instance unanswered: write a blank grid of its size.
    try {
      const lines = readFileSync(join(I, id, 'puzzle.txt'), 'utf8').split('\n');
      const [width, height] = lines[0].split(' ').map(Number);
      mkdirSync(join(O, id), { recursive: true });
      writeFileSync(join(O, id, 'solution.txt'), Array.from({ length: height }, () => '.'.repeat(width)).join('\n') + '\n');
    } catch {
      // nothing more can be done for this instance
    }
  }
}
