// The table of a group, filled in with reasons. Entries are numbers, 0 is the neutral element, -1 an empty place.
const range = (n) => [...Array(n).keys()];
const perms = (a) => (a.length < 2 ? [a] : a.flatMap((x, i) => perms([...a.slice(0, i), ...a.slice(i + 1)]).map((p) => [x, ...p])));
/** The renamings of n elements that keep the neutral one. */
const names = {};
const renamings = (n) => (names[n] ??= perms(range(n - 1).map((i) => i + 1)).map((p) => [0, ...p]));
export const copy = (T) => T.map((r) => [...r]);
export const full = (T) => T.every((r) => r.every((v) => v >= 0));
export function start(n) {
  const T = range(n).map(() => Array(n).fill(-1));
  for (let i = 0; i < n; i++) T[0][i] = T[i][0] = i;
  return T;
}
/** What may still stand in row i and column j: nothing that the row or the column holds already. */
export const left = (T, i, j) => range(T.length).filter((v) => !T[i].includes(v) && !T.some((r) => r[j] === v));

/** The next entry that is forced, or a contradiction (`bad`), or null. */
export function step(T) {
  const n = T.length, inner = range(n).slice(1);
  const triples = [];
  for (const x of inner) for (const y of inner) {
    const u = T[x][y];
    if (u < 0) continue;
    for (const z of inner) {
      const v = T[y][z];
      if (v < 0) continue;
      const l = T[u][z], r = T[x][v], t = { why: "brackets", x, y, z, u, v, l, r };
      if (l >= 0 && r >= 0 && l !== r) return { ...t, bad: true };
      if (l >= 0 !== r >= 0) triples.push(t);
    }
  }
  const open = inner.flatMap((i) => inner.filter((j) => T[i][j] < 0).map((j) => ({ i, j, may: left(T, i, j) })));
  const none = open.find((o) => !o.may.length);
  if (none) return { bad: true, why: "none", i: none.i, j: none.j };
  const single = open.find((o) => o.may.length === 1);
  if (single) return { why: "left", i: single.i, j: single.j, v: single.may[0] };
  for (const t of triples) {
    const to = t.l >= 0 ? { i: t.x, j: t.v, v: t.l, side: "right" } : { i: t.u, j: t.z, v: t.r, side: "left" };
    return { ...t, ...to, w: t.v, clash: !left(T, to.i, to.j).includes(to.v) };
  }
  for (const line of ["row", "column"])
    for (const i of inner)
      for (const v of range(n)) {
        const own = open.filter((o) => (line === "row" ? o.i : o.j) === i), holds = line === "row" ? T[i].includes(v) : T.some((r) => r[i] === v);
        if (holds) continue;
        const places = own.filter((o) => o.may.includes(v));
        if (!places.length) return { bad: true, why: "nowhere", line, i, v };
        if (places.length === 1) return { why: "place", line, i: places[0].i, j: places[0].j, v };
      }
  return null;
}
/** The values for a place, put together when only their names differ: when a renaming keeps everything that is known. */
export function cases(T, i, j) {
  const n = T.length;
  const same = renamings(n).filter((p) => p[i] === i && p[j] === j && T.every((r, a) => r.every((v, b) => T[p[a]][p[b]] === (v < 0 ? -1 : p[v]))));
  const out = [], seen = new Set(), may = left(T, i, j);
  for (const v of may) {
    if (seen.has(v)) continue;
    const orbit = [...new Set(same.map((p) => p[v]))].filter((x) => may.includes(x)).sort((a, b) => a - b);
    orbit.forEach((x) => seen.add(x));
    out.push(orbit);
  }
  return out;
}
/** A renaming that makes A into B, if there is one. */
export const renaming = (A, B) => renamings(A.length).find((p) => A.every((r, i) => r.every((v, j) => B[p[i]][p[j]] === p[v])));
