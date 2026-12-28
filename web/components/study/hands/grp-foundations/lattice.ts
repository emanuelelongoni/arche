// The subgroups of a small group as a drawing: larger ones stand higher, and a line joins two if nothing lies between them.

import { generated, inverse, leaves, size, subgroups, upTo, type Group } from "./groups.ts";

export interface Drawn {
  all: number[][];
  /** For each subgroup its place, from 0 to 1 across and as a height in steps. */
  at: [number, number][];
  /** Pairs with nothing in between, the smaller one first. */
  lines: [number, number][];
  top: number;
}
export const inside = (h: number[], k: number[]) => h.every((x) => k.includes(x));
/** How often the lines cross or run through a dot, and then how far they go sideways. */
export function tangle(across: number[], high: number[], lines: [number, number][]): number {
  const at = ([i, j]: [number, number], y: number) => across[i] + ((across[j] - across[i]) * (y - high[i])) / (high[j] - high[i]);
  let bad = 0;
  lines.forEach((l, n) => {
    across.forEach((x, k) => (bad += +(high[l[0]] < high[k] && high[k] < high[l[1]] && Math.abs(at(l, high[k]) - x) < 0.05)));
    for (const m of lines.slice(0, n)) {
      const [y, z] = [Math.max(high[l[0]], high[m[0]]), Math.min(high[l[1]], high[m[1]])];
      if (y < z && (at(l, y) - at(m, y)) * (at(l, z) - at(m, z)) < -1e-9) bad++;
    }
  });
  return bad * 1000 + lines.reduce((s, [i, j]) => s + (across[i] - across[j]) ** 2, 0);
}
/** Exchange two places in a row as long as this makes the drawing simpler. */
function untangle(across: number[], high: number[], lines: [number, number][]) {
  let now = tangle(across, high, lines);
  for (let better = true; better; ) {
    better = false;
    for (const i of upTo(across.length))
      for (const j of upTo(i)) {
        if (high[i] !== high[j]) continue;
        [across[i], across[j]] = [across[j], across[i]];
        const next = tangle(across, high, lines);
        if (next < now - 1e-9) [now, better] = [next, true];
        else [across[i], across[j]] = [across[j], across[i]];
      }
  }
}
export function drawn(g: Group): Drawn {
  const all = subgroups(g);
  const below = (j: number) => upTo(all.length).filter((i) => i !== j && inside(all[i], all[j]));
  const lines = upTo(all.length).flatMap((j) => below(j).filter((i) => !below(j).some((m) => m !== i && inside(all[i], all[m]))).map((i): [number, number] => [i, j]));
  const high: number[] = [];
  for (const j of upTo(all.length)) high[j] = Math.max(-1, ...below(j).map((i) => high[i])) + 1;
  const top = Math.max(...high);
  const across: number[] = [];
  // Row by row from below, each subgroup near the middle of those that it covers.
  for (const r of upTo(top + 1)) {
    const mean = (j: number) => {
      const under = lines.filter((l) => l[1] === j && high[l[0]] < r).map((l) => across[l[0]]);
      return under.reduce((s, x) => s + x, 0) / (under.length || 1);
    };
    const row = upTo(all.length).filter((j) => high[j] === r);
    row.map((j) => [mean(j), j]).sort((a, b) => a[0] - b[0] || a[1] - b[1]).forEach(([, j], i) => (across[j] = (i + 1) / (row.length + 1)));
  }
  untangle(across, high, lines);
  return { all, at: all.map((_, j) => [across[j], high[j]]), lines, top };
}
export const meet = (h: number[], k: number[]) => h.filter((x) => k.includes(x));
export const join = (g: Group, h: number[], k: number[]) => generated(g, [...h, ...k]);
/** All products hk, sorted. */
export const products = (g: Group, h: number[], k: number[]) => [...new Set(h.flatMap((x) => k.map((y) => g.times(x, y))))].sort((a, b) => a - b);
export const union = (h: number[], k: number[]) => [...new Set([...h, ...k])].sort((a, b) => a - b);
export const isSubgroup = (g: Group, set: number[]) => set.length > 0 && !leaves(g, set, "ab⁻¹");
/** The conjugate g·h·g⁻¹. */
export const conjugate = (g: Group, x: number, h: number) => g.times(g.times(x, h), inverse(g, x));
export const isNormal = (g: Group, h: number[]) => upTo(size(g)).every((x) => h.every((y) => h.includes(conjugate(g, x, y))));
/** The smallest normal subgroup that contains a set. */
export const normalClosure = (g: Group, set: number[]) => generated(g, upTo(size(g)).flatMap((x) => set.map((h) => conjugate(g, x, h))));
/** Do all elements of a set commute with each other? */
export const commuting = (g: Group, h: number[]) => h.every((x) => h.every((y) => g.times(x, y) === g.times(y, x)));
/** A way to pair off the subgroups of two groups that respects inclusion both ways, if there is one: the partner of each subgroup of g. */
export function samePattern(g: Group, h: Group): number[] | null {
  const [a, b] = [subgroups(g), subgroups(h)];
  if (a.length !== b.length) return null;
  const table = (s: number[][]) => s.map((x) => s.map((y) => inside(x, y)));
  const [p, q] = [table(a), table(b)];
  const count = (t: boolean[][], i: number) => `${t[i].filter(Boolean).length},${t.filter((r) => r[i]).length}`;
  const to: number[] = [];
  const go = (i: number): boolean =>
    i === a.length ||
    upTo(b.length).some((j) => {
      if (to.includes(j) || count(p, i) !== count(q, j) || upTo(i).some((k) => p[k][i] !== q[to[k]][j] || p[i][k] !== q[j][to[k]])) return false;
      to[i] = j;
      if (go(i + 1)) return true;
      to.length = i;
      return false;
    });
  return go(0) ? to : null;
}
