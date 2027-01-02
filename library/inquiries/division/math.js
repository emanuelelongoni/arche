// The mathematics of the pieces of "Two ropes".
export const gcd = (a, b) => { a = Math.abs(a), b = Math.abs(b); while (b) [a, b] = [b, a % b]; return a; };

// ---- the game
export const PAIRS = [[25, 7], [8, 5], [30, 18], [47, 29], [21, 13]];
/** Can the player to move win? */
export const good = (a, b) => {
  if (a < b) [a, b] = [b, a];
  return a === b || 2 * a > b * (1 + Math.sqrt(5));
};
export const moves = (a, b) => { const big = Math.max(a, b), small = Math.min(a, b); return Array.from({ length: Math.floor(big / small) }, (_, i) => i + 1); };
export const take = (a, b, k) => (a >= b ? [a - k * b, b] : [a, b - k * a]);
/** The number of times the machine takes the smaller number away. */
export const reply = (a, b) => {
  const all = moves(a, b);
  return all.find((k) => { const [c, d] = take(a, b, k); return !c || !d || !good(c, d); }) ?? 1;
};
export const over = (a, b) => !a || !b;
export const gameSays = (a, b, turn, last) => {
  const said = last ? `The machine took $${last[1]}$ away ${last[0] === 1 ? "once" : `$${last[0]}$ times`}. ` : "";
  if (over(a, b)) return `${said}${turn === "you" ? "It has written the $0$ and has won." : "You have written the $0$ and have won."} Beside it stands $${a || b}$.`;
  return `${said}It is your move from $${Math.max(a, b)}$ and $${Math.min(a, b)}$.`;
};

// ---- the ropes. A number is a pair [p, q] in lowest terms with q >= 0, and [1, 0] is infinity.
export const tidy = (p, q) => { if (q < 0) (p = -p), (q = -q); if (!q) return [1, 0]; const g = gcd(p, q) || 1; return [p / g + 0, q / g]; };
export const twist = ([p, q]) => (q ? tidy(p + q, q) : [1, 0]);
export const turn = ([p, q]) => tidy(-q, p);
export const name = ([p, q]) => (!q ? "\\infty" : q === 1 ? `${p}` : `${p < 0 ? "-" : ""}\\frac{${Math.abs(p)}}{${q}}`);
/** A tight picture: whole numbers n1, n2, ... with x = n1 - 1/(n2 - 1/(...)), all crossings of one kind. The last may be null, for infinity. */
export const word = ([p, q]) => {
  const w = [];
  while (q) { const n = Math.trunc(p / q); w.push(n); const r = p - n * q; if (!r) return w; [p, q] = tidy(-q, r); }
  return [...w, null];
};
export const crossings = (x) => word(x).reduce((s, n) => s + Math.abs(n ?? 0), 0);
/** Lines in the unit square, from below to above: { rope, over, at: four points of a Bézier curve }. */
export const lines = (x) => {
  const w = word(x);
  let segs, ends;
  const start = () => { segs = [{ rope: 0, over: true, at: [[0, 0], [0.3, 0.32], [0.7, 0.32], [1, 0]] }, { rope: 1, over: true, at: [[0, 1], [0.3, 0.68], [0.7, 0.68], [1, 1]] }]; ends = [0, 0, 1, 1]; };
  const quarter = () => { segs = segs.map((s) => ({ ...s, at: s.at.map(([a, b]) => [1 - b, a]) })); ends = [ends[2], ends[0], ends[3], ends[1]]; };
  start();
  let inner = 1.4;
  const list = [...w].reverse();
  list.forEach((n, i) => {
    if (n === null) return quarter();
    if (i > 0) quarter();
    const k = Math.abs(n);
    if (!k) return;
    const a = i === 0 ? 0 : inner / (inner + k), c = (1 - a) / k;
    if (i === 0) segs = [];
    else segs = segs.map((s) => ({ ...s, at: s.at.map(([x, y]) => [a * x, y]) }));
    for (let j = 0; j < k; j++) {
      const l = a + j * c, r = l + c, [, ne, , se] = ends;
      const down = { rope: ne, at: [[l, 0], [l + c * 0.42, -0.16], [r - c * 0.42, 1.16], [r, 1]] }, up = { rope: se, at: [[l, 1], [l + c * 0.42, 1.16], [r - c * 0.42, -0.16], [r, 0]] };
      segs.push(...(n > 0 ? [{ ...down, over: false }, { ...up, over: true }] : [{ ...up, over: false }, { ...down, over: true }]));
      ends = [ends[0], se, ends[2], ne];
    }
    inner = Math.min(inner + 0.55 * k, 4);
  });
  return segs;
};
export const ropesSay = (x, count, shown) => {
  const what = !x[1] ? "The ropes stand upright, side by side." : !x[0] ? (count ? `After ${count} moves the ropes lie side by side again.` : "The ropes lie side by side.") : `There ${crossings(x) === 1 ? "is $1$ crossing" : `are $${crossings(x)}$ crossings`}, after ${count} ${count === 1 ? "move" : "moves"}.`;
  return shown ? `${what} The number is $${name(x)}$.` : what;
};
export const twistEnds = ([a, b, c, d]) => [a, d, c, 2 * d - b];
export const turnEnds = ([a, b, c, d]) => [c, a, d, b];
export const ofEnds = ([a, b, c]) => tidy(b - a, c - a);
export const endsSay = (e, x) => `Back: $${e[0]}$ and $${e[1]}$. Front: $${e[2]}$ and $${e[3]}$. Crosswise $${e[0]} + ${neg(e[3])} = ${e[0] + e[3]}$ and $${e[1]} + ${neg(e[2])} = ${e[1] + e[2]}$. The number of the ropes is $${name(x)}$.`;
const neg = (n) => (n < 0 ? `(${n})` : `${n}`);

// ---- the rhythm
export const RINGS = [[3, 8], [5, 8], [5, 12], [7, 12], [7, 19]];
export const remainders = (k, n) => Array.from({ length: n }, (_, j) => (j * k) % n < k);
/** Two stretches of the same length whose numbers of beats differ by two or more, or null: [length, first with few, first with many]. */
export const uneven = (p) => {
  const n = p.length;
  for (let m = 1; m <= n; m++) {
    const c = p.map((_, i) => { let s = 0; for (let t = 0; t < m; t++) s += p[(i + t) % n]; return s; });
    const lo = Math.min(...c), hi = Math.max(...c);
    if (hi - lo > 1) return [m, c.indexOf(lo), c.indexOf(hi), lo, hi];
  }
  return null;
};
export const rhythmSays = (p, k) => {
  const have = p.filter(Boolean).length, n = p.length;
  if (have < k) return `$${have}$ of $${k}$ beats are placed.`;
  if (have > k) return `$${have}$ beats are too many. There should be $${k}$.`;
  const u = uneven(p);
  return u ? `Not even: of two stretches with $${u[0]}$ places, one has $${u[4]}$ beats and the other $${u[3]}$.` : `Even: any two stretches of the same length differ by at most one beat. ($${k}$ beats in $${n}$ places.)`;
};

// ---- the bread, with big whole numbers
const big = (a, b) => (b ? big(b, a % b) : a);
export const LOAVES = [[2n, 5n], [6n, 7n], [4n, 13n], [5n, 121n]];
export const least = ([p, q]) => (q + p - 1n) / p;
export const cut = ([p, q], m) => { const a = p * m - q, b = q * m, g = big(a, b) || 1n; return [a / g, b / g]; };
export const greedy = (x) => { const out = []; while (x[0]) { const m = least(x); out.push(m); x = cut(x, m); } return out; };
export const frac = ([p, q]) => (p ? `\\frac{${p}}{${q}}` : "0");
export const breadSays = (first, rest, taken) => {
  if (!rest[0]) return `Nothing is left. $${frac(first)}$ is shared out in $${taken.length}$ ${taken.length === 1 ? "piece" : "pieces"}.`;
  return `${taken.length ? `$${taken.length}$ ${taken.length === 1 ? "piece" : "pieces"} so far. ` : ""}Rest: $${frac(rest)}$.`;
};

// ---- the coins
export const SHOPS = [[6, 9, 20], [5, 7, 9], [8, 11, 13]];
/** The smallest amounts for each remainder modulo a, with coins b and c. */
export const table = (a, b, c) => {
  const w = Array(a).fill(Infinity);
  for (let y = 0; y < a; y++) for (let z = 0; z < a; z++) { const s = b * y + c * z; if (s < w[s % a]) w[s % a] = s; }
  return w;
};
export const coinsSay = ([a, b, c], sum, best) => {
  const w = table(a, b, c), done = best.filter((v, i) => v === w[i]).length;
  if (done === a) return `You have paid $${sum}$. All $${a}$ hours have their cheapest amounts. The largest number that cannot be paid is $${Math.max(...w)} - ${a} = ${Math.max(...w) - a}$.`;
  return `You have paid $${sum}$, and the hand stands at $${sum % a}$. $${done}$ of $${a}$ hours have their cheapest amount.`;
};
