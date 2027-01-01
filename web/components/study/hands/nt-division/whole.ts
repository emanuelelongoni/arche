// Calculating with whole numbers, for the tools about division. No React here: the unit tests compare it with lists of all cases.

export const mod = (a: number, m: number) => ((a % m) + m) % m;
export const gcd = (a: number, b: number): number => (b ? gcd(b, a % b) : Math.abs(a));
export const upTo = (n: number) => Array.from({ length: Math.max(0, n) }, (_, i) => i);

export type Step = { a: number; b: number; q: number; r: number };
/** The divisions of Euclid's algorithm, a = qb + r and then b by r, until a remainder is 0. None if b is 0. */
export function euclid(a: number, b: number): Step[] {
  const out: Step[] = [];
  while (b) {
    const q = Math.floor(a / b);
    out.push({ a, b, q, r: a - q * b });
    [a, b] = [b, a - q * b];
  }
  return out;
}

/** The books beside the divisions: each number that occurs, and how it is reached, n = xa + yb. The last line is a way back to 0. */
export function books(a: number, b: number) {
  const lines = [
    { n: a, x: 1, y: 0 },
    { n: b, x: 0, y: 1 },
  ];
  for (const { q } of euclid(a, b)) {
    const [u, v] = lines.slice(-2);
    lines.push({ n: u.n - q * v.n, x: u.x - q * v.x, y: u.y - q * v.y });
  }
  return lines;
}

/** One solution of ax + by = c, that with the least x that is not negative, and the way back to 0 that leads to all the others. Null if there is none. For a, b >= 1. */
export function solve(a: number, b: number, c: number) {
  const d = gcd(a, b);
  if (c % d) return null;
  const { x } = books(a, b).at(-2)!;
  const step = { x: b / d, y: -a / d };
  const least = mod(mod(x, step.x) * mod(c / d, step.x), step.x);
  return { x: least, y: (c - a * least) / b, step };
}

/** How n is paid with coins of a and b, with as few coins of a as possible. Null if it cannot be paid. */
export function pay(a: number, b: number, n: number) {
  for (let x = 0; x * a <= n; x++) if ((n - x * a) % b === 0) return { x, y: (n - x * a) / b };
  return null;
}

/** The squares that are cut from a rectangle of a by b, the largest first, with the number of the division they belong to. */
export function squares(a: number, b: number) {
  const out: { x: number; y: number; side: number; at: number }[] = [];
  let [x, y, w, h, at] = [0, 0, a, b, 0];
  while (w > 0 && h > 0) {
    const side = Math.min(w, h);
    const wide = w >= h;
    const q = Math.floor(Math.max(w, h) / side);
    for (const i of upTo(q)) out.push({ x: x + (wide ? i * side : 0), y: y + (wide ? 0 : i * side), side, at });
    if (wide) [x, w] = [x + q * side, w - q * side];
    else [y, h] = [y + q * side, h - q * side];
    at++;
  }
  return out;
}

/** The classes x modulo m with cx = b. */
export const solutions = (c: number, b: number, m: number) => upTo(m).filter((x) => mod(c * x - b, m) === 0);

/** The members of the world 1, 1 + m, 1 + 2m, … into which n can be split so that no part can be split any more; each way in rising order. */
export function splittings(n: number, m: number, from = 1 + m): number[][] {
  if (n === 1) return [[]];
  const out: number[][] = [];
  for (let d = from; d * d <= n; d += m) if (n % d === 0 && whole(d, m)) for (const rest of splittings(n / d, m, d)) out.push([d, ...rest]);
  if (whole(n, m)) out.push([n]);
  return out;
}
/** Whether a member greater than 1 of that world cannot be split there. */
export function whole(n: number, m: number) {
  for (let d = 1 + m; d * d <= n; d += m) if (n % d === 0) return false;
  return n > 1;
}
/** The least number of the world that can be split in two ways, among the first so many. */
export function firstDouble(m: number, members = 400) {
  for (const i of upTo(members)) if (splittings(1 + i * m, m).length > 1) return 1 + i * m;
  return null;
}
