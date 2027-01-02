// What the pieces calculate.
export const mod = (a, n) => ((a % n) + n) % n;
export const gcd = (a, b) => (b ? gcd(b, a % b) : a);
// the settings of two wheels that one button reaches from (0, 0)
export const settings = (m, n) => { const out = []; let k = 0; do out.push([k % m, k % n]), k++; while (k % m || k % n); return out; };
// steps from each chosen place to the next, on a ring of n
export const gaps = (set, n) => { const s = [...set].sort((a, b) => a - b); return s.length < 2 ? [] : s.map((x, i) => mod(s[(i + 1) % s.length] - x, n)); };
export const even = (k, n) => Array.from({ length: k }, (_, i) => Math.ceil((i * n) / k));
export const row = (k, t, n) => Array.from({ length: k }, (_, i) => (i * t) % n);
// the remainders 1, g, g², … on division by p
export const powers = (g, p) => { const out = [1]; for (let x = g % p; x !== 1; x = (x * g) % p) out.push(x); return out; };
export const ROOT = { 11: 2, 13: 2, 17: 3, 19: 2 };
// ten tones: the height in column i
export const TONES = { up: Array.from({ length: 10 }, (_, i) => i + 1), three: Array.from({ length: 10 }, (_, i) => (3 * (i + 1)) % 11), powers: Array.from({ length: 10 }, (_, i) => [2, 4, 8, 5, 10, 9, 7, 3, 6, 1][i]) };
export const meet = (t, dx, dy) => t.filter((y, i) => t[i + dx] !== undefined && t[i + dx] === y + dy).length;
// a register: the new digit is the sum of the chosen cells
export const next = (w, c) => [...w.slice(1), w.reduce((a, d, i) => a + d * c[i], 0) % 2];
export const words = (c) => { const first = [1, ...Array(c.length - 1).fill(0)], out = [first]; for (let w = next(first, c); String(w) !== String(first); w = next(w, c)) out.push(w); return out; };
export const RING = words([1, 0, 1, 0, 0]).map((w) => w[0]);
// a card is written in five digits: red or black, then which suit, then the value
export const card = (w) => { const v = 4 * w[2] + 2 * w[3] + w[4] || 8; return [w[0] ? (w[1] ? "♥" : "♦") : w[1] ? "♠" : "♣", v === 1 ? "A" : String(v), w[0]]; };
export const window = (i) => Array.from({ length: 5 }, (_, j) => RING[(i + j) % 31]);
// the places of a share, and whether they are free
export const share = (a, d, n) => Array.from({ length: n / d }, (_, i) => (a + i * d) % n);
// leaves turned by a tenths of a degree: the different places and the lengths of the gaps
export const directions = (a, N) => [...new Set(Array.from({ length: N }, (_, i) => (i * a) % 3600))].sort((x, y) => x - y);
export const lengths = (a, N) => { const d = directions(a, N); return [...new Set(d.map((x, i) => (d.length === 1 ? 3600 : mod(d[(i + 1) % d.length] - x, 3600))))].sort((x, y) => x - y); };
