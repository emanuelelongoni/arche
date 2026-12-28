// The calculations behind the pieces, apart from drawing, so that check.mjs can test them.
export const many = (n, one, more) => `$${n}$ ${n === 1 ? one : more}`;

/** The strip of pennies. A move is [place, 1] for a split and [place, -1] for a merger. */
export const PLACES = 9;
export const start = () => Array.from({ length: PLACES }, (_, n) => +(n === 1));
export const may = (a, n, way, debts) => n > 0 && n < PLACES - 1 && (debts || (way > 0 ? a[n] > 0 : a[n - 1] > 0 && a[n + 1] > 0));
export const move = (a, n, way) => a.map((v, k) => (k === n ? v - way : Math.abs(k - n) === 1 ? v + way : v));
export const solved = (a) => a.every((v, n) => v === +(n === 7));
export function stripSays(a, moves) {
  if (solved(a)) return `Done, in ${many(moves, "move", "moves")}. The only penny is on place $7$.`;
  const debt = a.filter((v) => v < 0).reduce((s, v) => s - v, 0), have = a.filter((v) => v > 0).reduce((s, v) => s + v, 0);
  return `${many(moves, "move", "moves")}. There ${have === 1 ? "is" : "are"} ${many(have, "penny", "pennies")} on the strip${debt ? `, and ${many(debt, "penny is", "pennies are")} owed` : ""}.`;
}

/** Bars of four on a board of ten by ten. A bar is [column, row, across]. */
export const SIDE = 10, LONG = 4;
export const fields = ([x, y, across]) => Array.from({ length: LONG }, (_, k) => (across ? [x + k, y] : [x, y + k]));
export const fits = (bars, bar) => {
  const taken = new Set(bars.flatMap(fields).map(String));
  return fields(bar).every((f) => f[0] < SIDE && f[1] < SIDE && !taken.has(String(f)));
};
export function free(bars) {
  const taken = new Set(bars.flatMap(fields).map(String)), n = Array(LONG).fill(0);
  for (let x = 0; x < SIDE; x++) for (let y = 0; y < SIDE; y++) if (!taken.has(`${x},${y}`)) n[(x + y) % LONG]++;
  return n;
}
export const barsSay = (bars) => `${many(bars.length, "bar", "bars")}. Free fields with the numbers $0, 1, 2, 3$: $${free(bars).join(", ")}$.`;

/** Nets: points in a picture of 400 by 400, and lines. */
const ring = (n, r, turn = 0) => Array.from({ length: n }, (_, i) => [200 + r * Math.sin((2 * Math.PI * (i + turn)) / n), 200 - r * Math.cos((2 * Math.PI * (i + turn)) / n)]);
const five = [0, 1, 2, 3, 4];
export const NETS = [
  { name: "Net 1", at: [...ring(3, 170), ...ring(3, 70, 0.5)], lines: [[0, 1], [1, 2], [0, 2], [3, 4], [4, 5], [3, 5], [0, 3], [1, 3], [1, 4], [2, 4], [2, 5], [0, 5]] },
  { name: "Net 2", at: [...ring(5, 165), [200, 200]], lines: five.flatMap((i) => [[i, (i + 1) % 5], [i, 5]]) },
  { name: "Net 3", at: [...ring(5, 170), ...ring(5, 85)], lines: five.flatMap((i) => [[i, (i + 1) % 5], [i, i + 5], [5 + i, 5 + ((i + 2) % 5)]]) },
  { name: "Net 4", at: [[200, 30], [70, 190], [160, 215], [60, 365], [330, 190], [240, 215], [340, 365]], lines: [[0, 1], [0, 2], [1, 2], [1, 3], [2, 3], [0, 4], [0, 5], [4, 5], [4, 6], [5, 6], [3, 6]] },
];
export const clashes = (net, c) => net.lines.filter(([a, b]) => c[a] !== null && c[a] === c[b]);
export function netSays(net, c) {
  const none = c.filter((v) => v === null).length, bad = clashes(net, c).length;
  if (!none && !bad) return "All points are coloured, and no line joins equal colours.";
  return `${none ? `${many(none, "point has", "points have")} no colour yet.` : "All points are coloured."} ${bad ? `${many(bad, "line joins", "lines join")} equal colours.` : "No line joins equal colours."}`;
}

/** Purses: how many cents, nickels, dimes, quarters. A rule takes and gives. */
export const WORTH = [1, 5, 10, 25];
export const RULES = [
  { take: [5, 0, 0, 0], give: [0, 1, 0, 0], name: "$c^5 \\to n$" },
  { take: [0, 2, 0, 0], give: [0, 0, 1, 0], name: "$n^2 \\to d$" },
  { take: [0, 1, 2, 0], give: [0, 0, 0, 1], name: "$nd^2 \\to q$" },
  { take: [0, 0, 3, 0], give: [0, 1, 0, 1], name: "$d^3 \\to nq$" },
];
export const can = (p, r) => r.take.every((n, i) => p[i] >= n);
export const change = (p, r) => p.map((n, i) => n - r.take[i] + r.give[i]);
export const worth = (p) => p.reduce((s, n, i) => s + n * WORTH[i], 0);
export function ends(p, rules) {
  const next = rules.filter((r) => can(p, r));
  return next.length ? new Set(next.flatMap((r) => [...ends(change(p, r), rules)])) : new Set([p.join()]);
}
export function purseSays(p, rules) {
  const n = p.reduce((s, v) => s + v, 0);
  if (!n) return "The purse is empty.";
  return `${many(n, "coin", "coins")}, worth ${many(worth(p), "cent", "cents")}. ${rules.some((r) => can(p, r)) ? "An exchange is possible." : "No exchange is possible."}`;
}

/** Peg solitaire. Holes are written "i,j", counted from the middle. */
export const HOLES = [];
for (let j = 3; j >= -3; j--) for (let i = -3; i <= 3; i++) if (Math.abs(i) <= 1 || Math.abs(j) <= 1) HOLES.push([i, j]);
export const over = (from, to) => {
  const d = [to[0] - from[0], to[1] - from[1]];
  return (Math.abs(d[0]) === 2 && !d[1]) || (Math.abs(d[1]) === 2 && !d[0]) ? [from[0] + d[0] / 2, from[1] + d[1] / 2] : null;
};
export const jumps = (pegs, from) => HOLES.filter((to) => {
  const mid = over(from, to);
  return mid && pegs.has(String(from)) && pegs.has(String(mid)) && !pegs.has(String(to));
});
export function pegsSay(pegs) {
  const left = pegs.size, stuck = ![...pegs].some((p) => jumps(pegs, p.split(",").map(Number)).length);
  if (left === 1) return `One peg is left. It is ${pegs.has("0,0") ? "in the middle" : "in the middle of an outer edge"}.`;
  return `${many(left, "peg", "pegs")}. ${stuck ? "No jump is possible any more." : "A jump is possible."}`;
}
