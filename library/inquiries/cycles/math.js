// What the pieces calculate. A shuffle p moves the thing at place i to place p[i].
export const same = (n) => Array.from({ length: n }, (_, i) => i);
export const then = (p, q) => p.map((i) => q[i]);
export const back = (p) => { const q = []; p.forEach((j, i) => (q[j] = i)); return q; };
export const rings = (p) => { const seen = new Set(), out = []; p.forEach((_, i) => { if (seen.has(i)) return; const r = []; for (let j = i; !seen.has(j); j = p[j]) seen.add(j), r.push(j); out.push(r); }); return out; };
export const shape = (p) => rings(p).map((r) => r.length).sort((a, b) => b - a);
export const swap = (n, a, b) => { const p = same(n); [p[a], p[b]] = [b, a]; return p; };
export const crossed = (row) => row.reduce((s, x, i) => s + row.slice(i + 1).filter((y) => y < x).length, 0);
// a ladder: the rungs stand in levels, a rung k joins the lines k and k + 1. Gives who stands on each line at the bottom.
export const walk = (n, rungs) => { const row = same(n); for (const k of rungs) [row[k], row[k + 1]] = [row[k + 1], row[k]]; return row; };
// the double of a shape
export const double = (s) => s.flatMap((l) => (l % 2 ? [l] : [l / 2, l / 2])).sort((a, b) => b - a);
export const gcd = (a, b) => (b ? gcd(b, a % b) : a);
export const repeat = (s) => s.reduce((a, b) => (a * b) / gcd(a, b), 1);
// six players: the fifteen rounds and the six schedules
const key = (r) => r.map((g) => [...g].sort().join("")).sort().join(" ");
export const ROUNDS = (() => { const go = (l) => (l.length ? l.slice(1).flatMap((b) => go(l.filter((x) => x !== l[0] && x !== b)).map((r) => [[l[0], b], ...r])) : [[]]); return go(same(6)); })();
export const SCHEDULES = (() => {
  const free = (r, s) => !r.some(([a, b]) => s.some(([c, d]) => a === c && b === d)), out = [];
  const go = (from, l) => { if (l.length === 5) return out.push(l); for (let i = from; i < 15; i++) if (l.every((r) => free(r, ROUNDS[i]))) go(i + 1, [...l, ROUNDS[i]]); };
  go(0, []);
  return out;
})();
const name = (s) => s.map(key).sort().join("|"), NAMES = SCHEDULES.map(name);
// to which schedule each of the six goes, if the players are shuffled
export const act = (p) => SCHEDULES.map((s) => NAMES.indexOf(name(s.map((r) => r.map((g) => g.map((x) => p[x]))))));
