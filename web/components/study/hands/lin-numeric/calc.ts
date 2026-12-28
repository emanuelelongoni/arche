// Calculated answers: a pair of equations, elimination with few digits, two people who take turns, a walk downhill.
import { dec } from "../numbers.ts";
import { send, type Map2, type Vec } from "../lin-svd/plane.ts";

/** A promise "at most v" with n digits after the point, rounded up, so that what is shown is never less than v. */
export const atMost = (v: number, n: number) => dec(Math.ceil(v * 10 ** n - 1e-9) / 10 ** n, n);

export const len = (v: Vec) => Math.hypot(v[0], v[1]);
export const minus = (u: Vec, v: Vec): Vec => [u[0] - v[0], u[1] - v[1]];
export const inverse = ({ a, b, c, d }: Map2): Map2 => {
  const det = a * d - b * c;
  return { a: d / det, b: -b / det, c: -c / det, d: a / det };
};
export const after = (m: Map2, n: Map2): Map2 => ({ a: m.a * n.a + m.b * n.c, b: m.a * n.b + m.b * n.d, c: m.c * n.a + m.d * n.c, d: m.c * n.b + m.d * n.d });
export const power = (m: Map2, k: number): Map2 => (k ? after(m, power(m, k - 1)) : { a: 1, b: 0, c: 0, d: 1 });

/** The matrix with the rows (1, s) and (s, 1), for 0 <= s < 1: it stretches (1, 1) by 1 + s and (1, -1) by 1 - s. */
export const pair = (s: number): Map2 => ({ a: 1, b: s, c: s, d: 1 });
export const condition = (s: number) => (1 + s) / (1 - s);
/** By how much a relative error of the right side is enlarged, if the right side has the direction b and its error the direction e. */
export const gain = (m: Map2, b: Vec, e: Vec) => (len(send(inverse(m), e)) * len(b)) / (len(send(inverse(m), b)) * len(e));
/** The answer y to the system with the true answer (1, 1): its error, its residual, its backward error, and what the theorem promises. Too near to k = 1 the machine cannot tell on which side k lies. */
export function judge(s: number, y: Vec) {
  const [m, x]: [Map2, Vec] = [pair(s), [1, 1]];
  const b = send(m, x);
  const residual = len(minus(b, send(m, y)));
  const back = residual / ((1 + s) * len(y) + len(b));
  const k = back * condition(s);
  return { error: len(minus(y, x)) / len(x), residual, back, bound: k < 1 - 1e-6 ? (2 * k) / (1 - k) : null };
}

/** The nearest number with t decimal digits. */
export const round = (x: number, t: number) => Number(x.toPrecision(t));
/** Elimination for p x + y = 1, x + y = 2 with t digits, in this order or with the equations exchanged. `back` is what the second equation has become, if one adds the first one back without rounding. */
export function eliminate(p: number, t: number, exchanged: boolean) {
  const r = (x: number) => round(x, t);
  const [[a, b, u], [c, d, v]] = exchanged ? [[1, 1, 2], [p, 1, 1]] : [[p, 1, 1], [1, 1, 2]];
  const l = r(c / a);
  const [dd, vv] = [r(d - r(l * b)), r(v - r(l * u))];
  const y = dd ? r(vv / dd) : null;
  const x = y === null ? null : r(r(u - r(b * y)) / a);
  const plain = (z: number) => Number(z.toFixed(12));
  return { l, dd, vv, x, y, back: [plain(l * a), plain(l * b + dd), plain(l * u + vv)] };
}
export const exact = (p: number): Vec | null => (p === 1 ? null : [1 / (1 - p), (1 - 2 * p) / (1 - p)]);

/** Two lines through the solution, which is put at 0, given by the angles of their directions in degrees. Clara goes sideways to hers and Hugo up or down to his. */
export const across = (deg: number) => {
  const t = (deg * Math.PI) / 180;
  return Math.abs(Math.sin(t)) < 1e-9 ? null : Math.abs(Math.cos(t)) < 1e-9 ? 0 : Math.cos(t) / Math.sin(t);
};
export const up = (deg: number) => {
  const t = (deg * Math.PI) / 180;
  return Math.abs(Math.cos(t)) < 1e-9 ? null : Math.abs(Math.sin(t)) < 1e-9 ? 0 : Math.sin(t) / Math.cos(t);
};
/** By what one round multiplies the error. Clara and Hugo solve for x and y, or they exchange the unknowns. Null if one of them cannot answer. */
export function factor(clara: number, hugo: number, exchanged = false) {
  const [f, g] = exchanged ? [up(clara), across(hugo)] : [across(clara), up(hugo)];
  return f === null || g === null ? null : f * g + 0;
}
/** The corners of the staircase from a start, two for each round. */
export function stairs(clara: number, hugo: number, from: Vec, rounds: number, exchanged = false): Vec[] {
  const [f, g] = exchanged ? [up(clara), across(hugo)] : [across(clara), up(hugo)];
  const out = [from];
  if (f === null || g === null) return out;
  let [x, y] = from;
  for (let k = 0; k < rounds; k++) {
    if (exchanged) (y = f * x), out.push([x, y]), (x = g * y), out.push([x, y]);
    else (x = f * y), out.push([x, y]), (y = g * x), out.push([x, y]);
  }
  return out;
}

/** The bowl f(x) = (x² + n y²) / 2, and the lowest point on the line through `at` in the direction p. */
export const height = (n: number, [x, y]: Vec) => (x * x + n * y * y) / 2;
export const inner = (n: number, p: Vec, q: Vec) => p[0] * q[0] + n * p[1] * q[1];
export const lowest = (n: number, at: Vec, p: Vec): Vec => {
  const t = -inner(n, at, p) / inner(n, p, p);
  return [at[0] + t * p[0], at[1] + t * p[1]];
};
/** The angle of the direction that is conjugate to the angle given, from 0 to 180 degrees. */
export const conjugate = (n: number, deg: number) => {
  const t = (deg * Math.PI) / 180;
  const a = (Math.atan2(Math.cos(t), -n * Math.sin(t)) * 180) / Math.PI;
  return ((a % 180) + 180) % 180;
};
/** The polynomial with the value 1 at 0 and the zeros given. */
export const poly = (zeros: number[], t: number) => zeros.reduce((q, z) => q * (1 - t / z), 1);

/** One step of solving with A - mu I and shortening, for the matrix with the eigenvalues 3 on (1, 1) and 1 on (1, -1). Angles in degrees, measured from the line of (1, 1). */
export const turned = (deg: number, mu: number) => {
  const t = (deg * Math.PI) / 180;
  return (Math.atan2(Math.sin(t) * (3 - mu), Math.cos(t) * (1 - mu)) * 180) / Math.PI;
};
