// What the pieces of "The names fell off" calculate and say.
const R = (n) => Array.from({ length: n }, (_, i) => i);
/** All maps of n points to themselves that satisfy `ok`, as lists. */
export const maps = (n, ok = () => true) => R(n ** n).map((v) => R(n).map((i) => Math.floor(v / n ** i) % n)).filter(ok);
export const keeps = (pairs) => (f) => pairs.every(([a, b]) => f[a] === f[b] || pairs.some(([c, d]) => c === f[a] && d === f[b]));
const mix = (l, k) => l.map((_, i) => l[(i * k + 1) % l.length]);
export const THINGS = [
  { name: "The first thing", maps: mix(maps(2), 3) },
  { name: "The second thing", maps: mix(maps(3, keeps([[0, 1], [1, 2], [0, 2]])), 7) },
  { name: "The third thing", maps: mix(maps(3, keeps([[0, 1], [0, 2]])), 4) },
];
export const LETTERS = "ABCDEFGHIJK";
/** First g, then f. */
export const after = (f, g) => g.map((x) => f[x]);
export const table = (M) => M.map((f) => M.map((g) => M.findIndex((h) => String(h) === String(after(f, g)))));
export const tableSays = (t, i, j) => `First ${LETTERS[j]}, then ${LETTERS[i]}: this is ${LETTERS[t[i][j]]}.`;

// chase
const ring = (n) => R(n).map((i) => [i, (i + 1) % n]);
const round = (n, r, x = 220, y = 200) => R(n).map((i) => [x + r * Math.sin((2 * Math.PI * i) / n), y - r * Math.cos((2 * Math.PI * i) / n)]);
export const NETS = [
  { name: "Ring", at: round(6, 150), lines: ring(6) },
  { name: "Strip", at: R(8).map((i) => [55 + 47 * i, i % 2 ? 110 : 290]), lines: R(8).flatMap((i) => [[i, i + 1], [i, i + 2]]).filter(([, b]) => b < 8) },
  { name: "Cube", at: [[70, 50], [370, 50], [370, 350], [70, 350], [150, 130], [290, 130], [290, 270], [150, 270]], lines: [[0, 1], [1, 2], [2, 3], [3, 0], [4, 5], [5, 6], [6, 7], [7, 4], [0, 4], [1, 5], [2, 6], [3, 7]] },
  { name: "Board", at: R(9).map((k) => [80 + 140 * (k % 3), 60 + 140 * Math.floor(k / 3)]), lines: R(9).flatMap((a) => R(9).filter((b) => b > a && Math.abs((a % 3) - (b % 3)) < 2 && Math.abs(Math.floor(a / 3) - Math.floor(b / 3)) < 2).map((b) => [a, b])) },
];
export const near = (net) => net.at.map((_, v) => [v, ...net.lines.filter((l) => l.includes(v)).map(([a, b]) => (a === v ? b : a))]);
/** In how many moves of the cop the robber is caught, if the cop is to move; Infinity if never. */
export function solve(net) {
  const n = net.at.length, N = near(net), t = R(n).map((c) => R(n).map((r) => (c === r ? 0 : Infinity)));
  for (let k = 1, more = true; more; k++) {
    more = false;
    const now = [];
    for (const c of R(n)) for (const r of R(n)) if (t[c][r] === Infinity && N[c].some((d) => d === r || N[r].every((s) => t[d][s] < k))) now.push([c, r]);
    for (const [c, r] of now) { t[c][r] = k; more = true; }
  }
  return t;
}
const best = (list, v) => list.reduce((a, b) => (v(b) > v(a) ? b : a));
export const start = (t, c) => best(R(t.length), (r) => t[c][r]);
export const flee = (t, N, c, r) => best(N[r], (s) => t[c][s]);
/** Takes covered points away as long as there are any, and says what is left. */
export function foldAway(net) {
  const N = near(net).map((l) => new Set(l)), left = new Set(R(net.at.length));
  for (let more = true; more; ) { more = false; for (const v of left) for (const w of left) if (v !== w && left.has(v) && [...N[v]].every((x) => !left.has(x) || N[w].has(x))) { left.delete(v); more = true; } }
  return left.size;
}

// ring
export const walk = (steps, n) => steps.reduce((l, d) => [...l, (l[l.length - 1] + d + n) % n], [0]);
export function ringSays(steps, m, n) {
  const at = walk(steps, n).pop();
  if (steps.length < m) return `${steps.length} of ${m} steps are made. You stand at point ${at}.`;
  return at === 0 ? `After ${m} steps you are back. This is a map from the ring with ${m} points to the ring with ${n}.` : `After ${m} steps you stand at point ${at} and not at the beginning.`;
}

// draw: networks on four points, by their six possible lines
export const SIX = [[0, 1], [1, 2], [2, 3], [3, 0], [0, 2], [1, 3]];
const perms = (l) => (l.length ? l.flatMap((x, i) => perms([...l.slice(0, i), ...l.slice(i + 1)]).map((p) => [x, ...p])) : [[]]);
const P4 = perms(R(4)), at = (a, b) => SIX.findIndex((l) => l.includes(a) && l.includes(b));
const moved = (code, p) => SIX.reduce((s, [a, b], i) => s + ((code >> i) & 1 ? 2 ** at(p[a], p[b]) : 0), 0);
export const type = (code) => Math.min(...P4.map((p) => moved(code, p)));
export const symmetries = (code) => P4.filter((p) => moved(code, p) === code).length;
const size = (c) => SIX.filter((_, i) => (c >> i) & 1).length;
export const TYPES = [...new Set(R(64).map(type))].sort((a, b) => size(a) - size(b) || a - b);
export const drawSays = (count) => { const n = count.reduce((a, b) => a + b, 0), k = count.filter(Boolean).length; return n ? `${n} ${n === 1 ? "network" : "networks"} drawn. ${k} of the 11 kinds ${k === 1 ? "has" : "have"} come.` : "Nothing is drawn yet."; };

// stubborn
export const EIGHT = [[1, 2], [1, 4], [2, 4], [2, 3], [3, 4], [3, 5], [4, 5], [1, 6], [2, 7], [5, 6], [5, 0], [6, 0], [6, 7], [7, 0]];
export const PLACE = [[330, 300], [70, 130], [190, 50], [330, 50], [250, 150], [450, 150], [170, 300], [60, 380]];
export const wrong = (col, off) => EIGHT.filter(([a, b]) => a !== off && b !== off && col[a] === col[b]);
export const stubbornSays = (col, off) => { const k = wrong(col, off).length; return `${off === null ? "All eight points are there" : `Point ${off} is taken away`}. ${k ? `${k} ${k === 1 ? "line joins" : "lines join"} points of the same colour.` : "No line joins points of the same colour."}`; };
