// The mathematics of the pieces, without a page.
export const mod = (x, n) => ((x % n) + n) % n;
/** A place is an hour 0..23 to the east. Its clock is ahead of 0 by this many hours, if the date line lies just to the east of the place "line". */
export const ahead = (place, line) => (mod(place, 24) <= line ? mod(place, 24) : mod(place, 24) - 24);

/** Bells every 1 + 24d hours in a week of k days: the hours of the week at which the first 25 ring. */
export const bells = (d, k) => Array.from({ length: 25 }, (_, i) => mod(i * (1 + 24 * d), 24 * k));
export const fits = (d, k) => bells(d, k)[24] === 0;

const bit = (v, i) => (v >> i) & 1;
/** Signs of the units u_x u_y, a row x = (x1, x2, x3) is the number x1 + 2 x2 + 4 x3. */
export function sign(x, y) {
  let s = bit(y, 0) * bit(x, 1) * bit(x, 2) + bit(x, 0) * bit(y, 1) * bit(x, 2) + bit(x, 0) * bit(x, 1) * bit(y, 2);
  for (let i = 0; i < 3; i++) for (let j = i; j < 3; j++) s += bit(x, i) * bit(y, j);
  return s % 2;
}
export const left = (x, y, z) => (sign(x, y) + sign(x ^ y, z)) % 2;
export const right = (x, y, z) => (sign(y, z) + sign(x, y ^ z)) % 2;

/** A nearly additive rule with hidden mistakes. */
export const noisy = (slope) => (n) => Math.round(slope * n) + (n === 0 ? 0 : [0, 1, -1, 1, 0, -1, -1, 0, 1, 1, -1][(n * n + 3 * n + (n >> 3)) % 11]);
export const floor = (slope) => (n) => Math.floor(slope * n + 1e-9);

/** Words: small letters, and capitals for their opposites. */
export const opposite = (c) => (c === c.toLowerCase() ? c.toUpperCase() : c.toLowerCase());
export const reduce = (w) => {
  const out = [];
  for (const c of w) out.at(-1) === opposite(c) ? out.pop() : out.push(c);
  return out.join("");
};
export const inverse = (w) => [...w].reverse().map(opposite).join("");
export const count = (w) => [...w].reduce((s, c, i) => s + (w.slice(i, i + 2) === "ab" ? 1 : w.slice(i, i + 2) === "BA" ? -1 : 0), 0);
export const bracket = (u, v) => reduce(u + v + inverse(u) + inverse(v));

/** A clock that is pushed: the position tomorrow, and the average speed. */
export const clock = (w, k) => (t) => t + w + (k / (2 * Math.PI)) * Math.sin(2 * Math.PI * t);
export const speed = (w, k, n) => {
  const F = clock(w, k);
  let t = 0;
  for (let i = 0; i < n; i++) t = F(t);
  return t / n;
};
