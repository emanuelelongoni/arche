// The mathematics of the pieces, without a page.
export const gcd = (a, b) => (b ? gcd(b, a % b) : Math.abs(a));
const big = (x) => BigInt(x);
/** The largest whole number whose square is at most n, for a BigInt n. */
export const root = (n) => {
  if (n < 2n) return n;
  let x = 1n << (big(n.toString(2).length) / 2n + 1n);
  for (;;) {
    const y = (x + n / x) >> 1n;
    if (y >= x) return x;
    x = y;
  }
};
export const isSquare = (n) => n >= 0 && Number.isInteger(Math.sqrt(n));
/** The smallest positive x, y with x² − dy² = 1, as BigInts. */
export const pell = (d) => {
  const D = big(d), a0 = root(D);
  let m = 0n, q = 1n, a = a0, [p0, p1, q0, q1] = [1n, a0, 0n, 1n];
  while (p1 * p1 - D * q1 * q1 !== 1n) {
    m = a * q - m;
    q = (D - m * m) / q;
    a = (a0 + m) / q;
    [p0, p1] = [p1, a * p1 + p0];
    [q0, q1] = [q1, a * q1 + q0];
  }
  return [p1, q1];
};
export const digits = (n) => String(n).length;

/** Equations for the board of remainders: the left side minus the right side. */
export const sides = {
  five: (x, y) => x * x - 5 * y * y - 2,
  seven: (x, y) => x ** 3 - 7 * y ** 3 - 3,
  two: (x, y) => x * x - 2 * y * y - 7,
  cube: (x, y) => y * y - x ** 3 - 7,
};
export const fits = (name, m) => {
  const out = [];
  for (let x = 0; x < m; x++) for (let y = 0; y < m; y++) if (sides[name](x, y) % m === 0) out.push([x, y]);
  return out;
};

export const triangle = (m, n) => [m * m - n * n, 2 * m * n, m * m + n * n];

/** x⁴ + y⁴ between two squares: [sum, root below, distance to the nearer square, its root]. */
export const miss = (x, y) => {
  const s = x ** 4 + y ** 4, r = Math.floor(Math.sqrt(s)), down = s - r * r, up = (r + 1) ** 2 - s;
  return { s, r, down, up, near: Math.min(down, up), at: down <= up ? r : r + 1 };
};

/** Exchange the number at place i of a sorted triple. */
export const swap = (t, i) => {
  const [a, b] = t.filter((_, j) => j !== i);
  return [a, b, 3n * a * b - t[i]].sort((u, v) => (u < v ? -1 : u > v ? 1 : 0));
};

export const sum = (a, b) => ((b - a + 1) * (a + b)) / 2;
/** The house in a street of N whose two sides differ least. */
export const friend = (N) => {
  let best;
  for (let n = 1; n <= N; n++) {
    const left = sum(1, n - 1), right = sum(n + 1, N), d = Math.abs(left - right);
    if (!best || d < best.d) best = { n, left, right, d };
  }
  return best;
};

/** Numbers x + y√7 with a small norm k that is not 1. */
export const small = (() => {
  const out = [];
  for (let y = 1; y <= 300; y++)
    for (let x = Math.floor(y * Math.sqrt(7)); x <= Math.ceil(y * Math.sqrt(7)); x++) {
      const k = x * x - 7 * y * y;
      if (x > 0 && Math.abs(k) <= 6 && k !== 1) out.push([x, y, k]);
    }
  return out;
})();
/** The quotient of two of them, before division by k. */
export const quotient = ([a, b], [c, d]) => [a * c - 7 * b * d, c * b - a * d];

/** The cube of (a + b√−11)/2, again as twice its parts. */
export const cube = (a, b) => [(a ** 3 - 33 * a * b * b) / 4, (3 * a * a * b - 11 * b ** 3) / 4];

/** Which n up to 100 have reported when y has gone from 0 to B. */
export const reports = {
  composite: (n, B) => {
    for (let y = 0; y <= B && y + 2 <= n / 2; y++) if (n % (y + 2) === 0) return true;
    return false;
  },
  power: (n, B) => {
    for (let y = 0; y <= B && 2 * y + 3 <= n; y++) if (n % (2 * y + 3) === 0) return true;
    return false;
  },
  square: (() => {
    const first = [];
    for (let n = 1; n <= 100; n++) first[n] = isSquare(n) ? null : pell(n)[1];
    return (n, B) => first[n] !== null && first[n] <= big(B) + 1n;
  })(),
};

/** (a + bs)/2 as a formula. */
export function spell(a, b) {
  const whole = a % 2 === 0 && b % 2 === 0, [p, q] = whole ? [a / 2, b / 2] : [a, b];
  const s = q ? `${Math.abs(q) === 1 ? "" : Math.abs(q)}s` : "";
  const text = !q ? `${p}` : !p ? `${q < 0 ? "-" : ""}${s}` : `${p} ${q < 0 ? "-" : "+"} ${s}`;
  return whole ? `$${text}$` : `$\\frac{${text}}2$`;
}

/** What the piece "pairs" says about the numbers that are chosen. */
export function talk(two) {
  if (!two.length) return "Choose two numbers.";
  const [v, w] = two;
  if (!w) return `$${v[0]} + ${v[1] > 1 ? v[1] : ""}\\sqrt7$ has the norm $${v[2]}$. Choose a second number.`;
  const k = v[2];
  if (w[2] !== k) return `The norms are $${k}$ and $${w[2]}$. The quotient does not have the norm $1$.`;
  const [p, q] = quotient(v[0] > w[0] ? v : w, v[0] > w[0] ? w : v), n = Math.abs(k);
  const s = Math.sign(k), P = p * s, Q = q * s;
  if (P % n || Q % n) return `The quotient has the norm $1$, but it is $\\frac{${P} ${Q < 0 ? "-" : "+"} ${Math.abs(Q)}\\sqrt7}{${n}}$, and the fractions do not go away.`;
  const [x, y] = [P / n, Q / n];
  return `The quotient is $${x} ${y < 0 ? "-" : "+"} ${Math.abs(y)}\\sqrt7$. *Both numbers are whole*, and $${Math.abs(x)}^2 - 7 \\cdot ${Math.abs(y)}^2 = 1$.`;
}
