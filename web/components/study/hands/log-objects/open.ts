/** Open sets of the line, made of the pieces between the points 1, 2, 3 and of these points.
    A list of seven: piece, 1, piece, 2, piece, 3, piece. Such a set is open if a point is in it only with both pieces beside it. */
export type Open = boolean[];
export const opened = (s: Open): Open => s.map((o, i) => o && (i % 2 === 0 || (s[i - 1] && s[i + 1])));
export const or = (u: Open, v: Open) => u.map((o, i) => o || v[i]);
export const and = (u: Open, v: Open) => u.map((o, i) => o && v[i]);
/** The largest open set that together with u stays in v. */
export const then = (u: Open, v: Open) => opened(u.map((o, i) => !o || v[i]));
export const NONE: Open = Array(7).fill(false);
export const not = (u: Open) => then(u, NONE);
export const whole = (u: Open) => u.every(Boolean);
