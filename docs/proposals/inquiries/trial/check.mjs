// Tests the pages' own data and engine: node check.mjs <built folder>. The cabinet by numbers, the table by going through whole proofs.
import path from "node:path";
import { pathToFileURL } from "node:url";
const from = (f) => import(pathToFileURL(path.resolve(process.argv[2], f)).href);
const { cases, copy, full, renaming, start, step } = await from("engine.js");
const { DATA } = await from("cabinet.js");
let bad = 0;
const must = (ok, what) => {
  if (!ok) bad++, console.log("WRONG:", what);
};

/* The table: every full table is a group, and every way of choosing finds the same number of groups. */
const isGroup = (T) => T.every((r, x) => new Set(r).size === T.length && r.every((_, y) => T.every((_, z) => T[T[x][y]][z] === T[x][T[y][z]])));
function solve(T0) {
  const T = copy(T0);
  for (let s; (s = step(T)); T[s.i][s.j] = s.v) if (s.bad || s.clash) return { groups: [], cases: 1 };
  if (full(T)) {
    must(isGroup(T), "a full table that is no group");
    return { groups: [T], cases: 1 };
  }
  const open = T.flatMap((r, i) => r.flatMap((v, j) => (v < 0 ? [[i, j]] : []))), [i, j] = open[Math.floor(Math.random() * open.length)];
  const all = { groups: [], cases: 0 };
  for (const [v] of cases(T, i, j)) {
    const U = copy(T);
    U[i][j] = v;
    const one = solve(U);
    all.cases += one.cases;
    for (const g of one.groups) if (!all.groups.some((h) => renaming(g, h))) all.groups.push(g);
  }
  return all;
}
for (const [n, count] of [[2, 1], [3, 1], [4, 2], [5, 1], [6, 2]]) {
  const runs = Array.from({ length: n > 5 ? 25 : 200 }, () => solve(start(n)));
  must(runs.every((r) => r.groups.length === count), `the number of groups with ${n} elements`);
  console.log(`${n} elements: ${count} up to the names, ${Math.min(...runs.map((r) => r.cases))} to ${Math.max(...runs.map((r) => r.cases))} cases`);
}

/* The cabinet: does each map stay in its space, does its column fit, and which points stay? */
const { SPACES, MAPS } = DATA;
const inside = (S, x) => Number.isFinite(x) && !(S.holes ?? []).some((h) => Math.abs(x - h) < 1e-12) && (S.from === -4 || x >= S.from) && (S.to !== 1 || x <= 1);
const trays = new Set(["020", "021", "022"]); // the circle: a quarter turn, a mirror, leave all alone
for (const [s, S] of Object.entries(SPACES)) {
  if (S.circle) continue;
  const xs = [];
  for (let k = -400; k <= 400; k++) xs.push(k / 100, k * 7.3);
  for (let k = 1; k < 60; k++) xs.push(k / 1000, -k / 1000, 1 - k / 1000);
  const X = [...new Set(xs)].filter((x) => inside(S, x));
  for (const [m, M] of Object.entries(MAPS)) {
    const F = M.all ?? M.on[s], stays = X.every((x) => inside(S, M.f(x)));
    must(stays === Array.isArray(F), `${s}.${m}: does it stay in the space?`);
    if (!Array.isArray(F)) continue;
    let most = 0;
    for (const x of X) for (const y of X) if (x !== y) most = Math.max(most, Math.abs(M.f(x) - M.f(y)) / Math.abs(x - y));
    const col = most > 1 + 1e-9 ? 3 : most > 1 - 1e-9 ? 2 : most > 0.98 ? 1 : 0;
    must(col === F[0], `${s}.${m}: column ${col}, the page says ${F[0]}`);
    const fixed = X.filter((x) => Math.abs(M.f(x) - x) < 1e-12);
    must(F[1] === "all" ? fixed.length === X.length : fixed.length === F[1].length && F[1].every((p) => inside(S, p) && Math.abs(M.f(p) - p) < 1e-12), `${s}.${m}: points that stay`);
    if (F[0] < 3) trays.add(`${S.row}${F[0]}${F[1] === "all" ? 2 : Math.min(2, F[1].length)}`);
  }
}
must(trays.size === 18, `${trays.size} trays can be filled`);
console.log(`cabinet: ${trays.size} of 27 trays can be filled`);
console.log(bad ? `${bad} wrong` : "all right");
process.exit(bad ? 1 : 0);
