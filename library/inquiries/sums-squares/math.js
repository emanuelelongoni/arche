// The mathematics of the pieces of "On the dots", without a page.
export const range = (n, from = 0) => Array.from({ length: n }, (_, i) => i + from);
export const mod = (a, m) => ((a % m) + m) % m;
export const gcd = (a, b) => (b ? gcd(b, a % b) : Math.abs(a));
export const dot = (u, v) => u.reduce((s, x, i) => s + x * v[i], 0);
export const flat = (A) => A[0].map((_, j) => A.map((r) => r[j]));
export const mul = (A, B) => A.map((r) => flat(B).map((c) => dot(r, c)));
/** n if the rows of A are perpendicular and all have the square length n, otherwise 0. */
export const cube = (A) => (A.every((r, i) => A.every((s, j) => dot(r, s) === (i === j ? dot(A[0], A[0]) : 0))) ? dot(A[0], A[0]) : 0);
export const twoSquares = (n) => range(Math.floor(Math.sqrt(n)) + 1).some((a) => Number.isInteger(Math.sqrt(n - a * a)));
export const many = (n, one, more) => `${n} ${n === 1 ? one : more}`;
const m1 = (x) => (x < 0 ? `(${x})` : `${x}`);

// board
export const corners = ([a, b]) => [[0, 0], [a, b], [a - b, a + b], [-b, a]];
export const saysBoard = ([a, b], found) => {
  const n = a * a + b * b, how = a * b === 0 ? "The square lies straight." : Math.abs(a) === Math.abs(b) ? "The square stands on a corner." : "The square stands askew.";
  return `The side goes ${step(a, "to the right", "to the left")} and ${step(b, "up", "down")}. ${how} Its area is $${n}$.${n > 20 ? " This is more than $20$ and is not kept below." : ""}${[...found].length === 12 ? " You have found all there are up to $20$." : ""}`;
};
const step = (a, plus, minus) => `$${Math.abs(a)}$ ${a < 0 ? minus : plus}`;

// pattern
export const moduli = [7, 5, 10, 11, 13, 17];
export const coloured = (p, n, [x, y]) => mod(y - n * x, p) === 0;
export const survives = (p, n) => mod(n * n + 1, p) === 0;
/** A coloured dot other than (0, 0) that is nearest to it. Among several, one with the largest first coordinate. */
export const nearest = (p, n) => {
  let best = [0, p];
  for (let x = -p; x <= p; x++) for (let y = -p; y <= p; y++) if ((x || y) && coloured(p, n, [x, y])) { const d = x * x + y * y, e = best[0] ** 2 + best[1] ** 2; if (d < e || (d === e && x > best[0])) best = [x, y]; }
  return best;
};
export const saysPattern = (p, n) => {
  const s = `$${n}^2 + 1 = ${n * n + 1}$`;
  if (!survives(p, n)) return `Not all coloured dots go to coloured dots. Here ${s}, and this is not divisible by $${p}$.`;
  const [a, b] = nearest(p, n);
  return `All coloured dots go to coloured dots. Here ${s}, and this is divisible by $${p}$. The squares have the side $(${a}, ${b})$, and $${m1(a)}^2 + ${m1(b)}^2 = ${p}$.`;
};

// nest
export const cells = [[2, 1], [1, 2], [1, 1], [3, 2], [2, 3]];
export const on = ([a, b], [c, d]) => [a * c - b * d, b * c + a * d];
/** One of the four sides of a square, always the same one. */
export const position = ([a, b]) => { let v = [a, b]; for (let i = 0; i < 4; i++, v = [-v[1], v[0]]) if (v[0] > 0 && v[1] >= 0) return v.join(); return "0,0"; };
export const saysNest = (cell, [c, d], found) => {
  const m = cell[0] ** 2 + cell[1] ** 2, n = c * c + d * d, [x, y] = on(cell, [c, d]);
  return `The cells have the area $${m}$, and the square has ${n === 1 ? "the area of one cell" : `the area of $${n}$ cells`}. So its area is $${m} \\cdot ${n} = ${m * n}$. Its side is $(${x}, ${y})$. Positions with the area $65$ so far: ${found.size}${found.size === 4 ? ". There are no more" : ""}.`;
};

// crate: the sizes of the entries
export const crates = [
  { edge: 3, sizes: [[1, 2, 2], [2, 1, 2], [2, 2, 1]] },
  { edge: 7, sizes: [[2, 3, 6], [3, 6, 2], [6, 2, 3]] },
  { edge: 9, sizes: [[1, 4, 8], [4, 7, 4], [8, 4, 1]] },
];
export const pairs = (n) => range(n).flatMap((i) => range(n - i - 1, i + 1).map((j) => [i, j]));
const names = ["first", "second", "third", "fourth"];
export const saysCrate = (A) => {
  const e = Math.sqrt(dot(A[0], A[0])), P = pairs(3).map(([i, j]) => [i, j, dot(A[i], A[j])]), bad = P.filter((p) => p[2]);
  if (!bad.length) return `All three pairs are perpendicular. This is a cube with the edge $${e}$, and its volume is $${e ** 3}$.`;
  const [i, j, v] = bad[0];
  return `${bad.length === 3 ? "No pair is" : bad.length === 2 ? "One pair of the three is" : "Two of the three pairs are"} perpendicular. For the ${names[i]} and the ${names[j]} edge the sum of the products is $${v}$.`;
};

// turned
export const turnBy = (p, q) => { const a = q * q - p * p, b = 2 * p * q, c = p * p + q * q, g = gcd(gcd(a, b), c); return [a / g, b / g, c / g]; };
export const meets = ([a, b, c], [x, y]) => mod(a * x - b * y, c) === 0 && mod(b * x + a * y, c) === 0;
export const saysTurned = (p, q) => {
  const [a, b, c] = turnBy(p, q);
  if (c === 1) return "This is a quarter turn, and all dots meet.";
  return `Here $p = ${p}$ and $q = ${q}$. The turn sends $(${c}, 0)$ to $(${a}, ${b})$. One dot in $${c}$ meets another one.`;
};

// signs
export const letters = ["abcd", "badc", "cdab", "dcba"];
/** Do two rows with these signs cancel for all numbers a, b, c, d? */
export const cancels = (S, i, j) => { const sum = {}; range(4).forEach((k) => { const key = [letters[i][k], letters[j][k]].sort().join(""); sum[key] = (sum[key] ?? 0) + S[i][k] * S[j][k]; }); return Object.values(sum).every((x) => x === 0); };
export const saysSigns = (S) => {
  const bad = pairs(4).filter(([i, j]) => !cancels(S, i, j));
  if (!bad.length) return "All six pairs of rows are perpendicular, for all numbers $a, b, c, d$. This is a cube with four edges.";
  return `${["None", "One", "Two", "Three", "Four", "Five"][6 - bad.length]} of the six pairs ${bad.length > 4 ? "is" : "are"} perpendicular for all numbers. Look at the ${names[bad[0][0]]} and the ${names[bad[0][1]]} row.`;
};
export const four = ([a, b, c, d]) => [[a, b, c, d], [-b, a, -d, c], [-c, d, a, -b], [-d, -c, b, a]];
export const otherFour = ([a, b, c, d]) => [[a, b, c, d], [-b, a, d, -c], [-c, -d, a, b], [-d, c, -b, a]];
export const inSpace = ([a, b, c, d]) => [
  [a * a + b * b - c * c - d * d, 2 * (b * c - a * d), 2 * (b * d + a * c)],
  [2 * (b * c + a * d), a * a - b * b + c * c - d * d, 2 * (c * d - a * b)],
  [2 * (b * d - a * c), 2 * (c * d + a * b), a * a - b * b - c * c + d * d],
];

// fractions
const big = (x, y) => (y ? big(y, x % y) : x < 0n ? -x : x);
export const F = (n, d = 1n) => { n = BigInt(n), d = BigInt(d); const g = big(n, d) || 1n; return d < 0n ? [-n / g, -d / g] : [n / g, d / g]; };
export const plus = (x, y) => F(x[0] * y[1] + y[0] * x[1], x[1] * y[1]);
export const times = (x, y) => F(x[0] * y[0], x[1] * y[1]);
export const over = (x, y) => F(x[0] * y[1], x[1] * y[0]);
export const neg = (x) => [-x[0], x[1]];
export const same = (x, y) => x[0] === y[0] && x[1] === y[1];
export const tex = ([n, d]) => (d === 1n ? `${n}` : `${n < 0n ? "-" : ""}\\frac{${n < 0n ? -n : n}}{${d}}`);

// exchange
const chi = [0, 1, -1, -1, 1], six = range(6).map((i) => range(6).map((j) => (i === j ? 0 : i === 0 || j === 0 ? 1 : chi[mod(i - j, 5)])));
const along = (B) => range(6).map((i) => range(6).map((j) => (i >> 1 === j >> 1 ? B[i & 1][j & 1] : 0)));
const mix = [0, 2, 4, 1, 5, 3];
export const sixes = [
  { n: 5, A: six, H: [2, 1, 0, 0] },
  { n: 10, A: mul(six, along([[1, 1], [-1, 1]])), H: [2, 2, 1, 1] },
  { n: 13, A: along([[2, 3], [-3, 2]]).map((r) => mix.map((j) => r[j])), H: [2, 2, 2, 1] },
];
/** y_1, …, y_6 as sums of multiples of z_1, …, z_4, x_5, x_6. */
export const begin = ({ n, A, H }) => {
  const T = four(H);
  return range(6).map((j) => range(6).map((i) => (i < 4 ? F(range(4).reduce((s, r) => s + T[r][i] * A[r][j], 0), n) : F(A[i][j]))));
};
export const allowed = (Y, i, sign) => !same(Y[i][i], F(sign));
/** Choose z_i so that y_i = sign · z_i, and put it in everywhere. */
export const exchange = (Y, i, sign) => {
  const k = over(F(1), plus(F(sign), neg(Y[i][i]))), z = Y[i].map((x, j) => (j === i ? F(0) : times(x, k)));
  return Y.map((y) => y.map((x, j) => (j === i ? F(0) : plus(x, times(y[i], z[j])))));
};
/** y_i as a list of terms in the numbers that are still free. */
export const terms = (n, Y, i) => {
  const names = ["z_1", "z_2", "z_3", "z_4", "x_5", "x_6"], list = Y[i].map((x, j) => [x, names[j]]).filter(([x]) => x[0] !== 0n);
  return list.map(([x, name], k) => { const minus = x[0] < 0n, size = minus ? neg(x) : x; return `${minus ? "-" : k ? "+" : ""}${same(size, F(1)) ? "" : tex(size)}${name}`; });
};
export const last = (Y) => [Y[4][4], Y[5][4]].map((x) => (x[0] < 0n ? neg(x) : x));
export const sumOf = (n, [x, y]) => {
  const d = (x[1] * y[1]) / big(x[1], y[1]), up = [x, y].map((v) => (v[0] * d) / v[1]);
  return `${n} = ` + up.map((v) => (d === 1n ? `${v}^2` : `\\Bigl(\\frac{${v}}{${d}}\\Bigr)^2`)).join(" + ");
};
export const saysExchange = ({ n }, Y, done) => {
  if (done === 4) return `Four squares have gone on each side. With $x_5 = 1$ and $x_6 = 0$ there remains $${sumOf(n, last(Y))}$.`;
  const c = Y[done][done], i = done + 1;
  return `In $y_${i}$ the number $z_${i}$ has the factor $${tex(c)}$. ${same(c, F(1)) ? `So $y_${i} = z_${i}$ does not determine $z_${i}$. Take the other sign.` : same(c, F(-1)) ? `So $y_${i} = -z_${i}$ does not determine $z_${i}$. Take the other sign.` : "Both signs are possible."}`;
};

// pack
export const ready = [0, 1, 2, 3].map((i) => range(7).map((j) => ([0, 1, 3].includes(mod(j - i, 7)) ? 1 : 0)));
export const isPack = (A) => A.every((r, i) => A.every((s, j) => dot(r, s) === (i === j ? 3 : 1)));
export const saysPack = (A) => {
  const size = range(3, 4).find((i) => dot(A[i], A[i]) !== 3);
  if (size !== undefined) return `Card ${size + 1} shows ${many(dot(A[size], A[size]), "picture", "pictures")}. It should be three.`;
  const bad = pairs(7).filter(([i, j]) => dot(A[i], A[j]) !== 1);
  if (!bad.length) return "The pack is complete. Any two cards have exactly one picture in common, and any two pictures are together on exactly one card.";
  const [i, j] = bad[0], n = dot(A[i], A[j]);
  return `The cards ${i + 1} and ${j + 1} have ${n ? `${n} pictures` : "no picture"} in common. ${bad.length === 1 ? "This is the only pair that is wrong." : `In all, ${bad.length} pairs are wrong.`}`;
};

// weigh
/** The variance of each weight divided by that of one reading, or null if the weighings do not determine all weights. (One of them may still be determined.) */
export const variances = (A) => {
  const k = A.length, M = mul(flat(A), A).map((r, i) => [...r.map((x) => F(x)), ...range(k).map((j) => F(i === j ? 1 : 0))]);
  for (let c = 0; c < k; c++) {
    const p = range(k - c, c).find((r) => M[r][c][0] !== 0n);
    if (p === undefined) return null;
    [M[c], M[p]] = [M[p], M[c]];
    const lead = M[c][c];
    M[c] = M[c].map((x) => over(x, lead));
    for (let r = 0; r < k; r++) if (r !== c) { const f = neg(M[r][c]); M[r] = M[r].map((x, j) => plus(x, times(f, M[c][j]))); }
  }
  return range(k).map((i) => M[i][k + i]);
};
export const value = ([n, d]) => Number(n) / Number(d);
export const saysWeigh = (A) => {
  const k = A.length, v = variances(A);
  if (!v) return "These weighings do not determine all weights: two different sets of weights give the same exact readings. So no variances are shown here, even if one of the weights can be found.";
  const worst = v.reduce((x, y) => (value(y) > value(x) ? y : x));
  if (v.every((x) => same(x, F(1, k)))) return `Every weight has $\\frac1${k}$ of the variance of a single reading. With $${k}$ weighings nothing better is possible.`;
  return `The largest variance is ${same(worst, F(1)) ? "that" : `$${tex(worst)}$ times that`} of a single reading. No plan with $${k}$ weighings gets any weight below $\\frac1${k}$ of it.`;
};
