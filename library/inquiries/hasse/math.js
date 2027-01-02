// The mathematics of the pieces, without a page.
export const gcd = (a, b) => (b ? gcd(b, a % b) : Math.abs(a));
export const mod = (a, n) => ((a % n) + n) % n;
export const isSquareMod = (a, p) => { for (let i = 0; i <= p / 2; i++) if ((i * i) % p === mod(a, p)) return true; return false; };
const isSquare = (n) => n >= 0 && Number.isInteger(Math.sqrt(n));

/** A solution of z² = ax² + by² with the smallest z, up to `top`. */
export const solve = (a, b, top = 2 * a * b) => { for (let z = 1; z <= Math.max(2, top); z++) for (let x = 0; a * x * x <= z * z; x++) { const r = z * z - a * x * x; if (r % b === 0 && isSquare(r / b)) return [x, Math.sqrt(r / b), z]; } return null; };
export const SIZE = 15;
export const TABLE = Array.from({ length: SIZE }, (_, i) => Array.from({ length: SIZE }, (_, j) => solve(i + 1, j + 1)));
export const tableSay = (a, b) => { const s = TABLE[a - 1][b - 1]; return s ? `$${a}$ and $${b}$ go together: $${s[2]}^2 = ${a} \\cdot ${s[0]}^2 + ${b} \\cdot ${s[1]}^2$.` : `$${a}$ and $${b}$ do not go together.`; };

// squares modulo p
export const squaresSay = (p, m) => { const s = isSquareMod(m, p); return m === 1 ? `Modulo $${p}$ there are $${(p - 1) / 2}$ squares other than $0$, and as many remainders that are not.` : s ? `Modulo $${p}$ the number $${m}$ is a square. Squares go to squares, and the others to others.` : `Modulo $${p}$ the number $${m}$ is no square. Squares go to the others, and the others go to squares.`; };

// boxes: z² = ax² + by², a condition modulo a and one modulo b
export const PAIRS = [[2, 7], [3, 13], [2, 17]];
const root = (n, p) => { for (let i = 1; i < p; i++) if ((i * i) % p === mod(n, p)) return i; };
/** The triples of the box, sorted into drawers, as a map from "r,s" to a list. Only drawers with at least two. */
export const drawers = ([a, b]) => {
  const m = root(b, a), k = root(a, b), all = new Map();
  for (let x = 0; x * x < b; x++) for (let y = 0; y * y < a; y++) for (let z = 0; z * z < a * b; z++) { const key = `${mod(z - m * y, a)},${mod(z - k * x, b)}`; all.set(key, [...(all.get(key) ?? []), [x, y, z]]); }
  return { total: a * b, triples: Math.ceil(Math.sqrt(a)) * Math.ceil(Math.sqrt(b)) * Math.ceil(Math.sqrt(a * b)), list: [...all.values()].sort((u, v) => u[0][2] - v[0][2] || u[0][0] - v[0][0] || u[0][1] - v[0][1]) };
};
export const value = ([a, b], [x, y, z]) => a * x * x + b * y * y - z * z;
export const boxSay = (pair, i) => {
  const d = drawers(pair), box = d.list[i], [a, b] = pair, t = (v) => `$(${v.join(", ")})$`;
  if (!box) return `This drawer is empty. There are $${d.triples}$ triples for $${d.total}$ drawers.`;
  if (box.length < 2) return `Only ${t(box[0])} lies here. There are $${d.triples}$ triples for $${d.total}$ drawers.`;
  const e = box[1].map((v, j) => v - box[0][j]), V = value(pair, e), abs = e.map(Math.abs);
  return `${t(box[0])} and ${t(box[1])} differ by ${t(e)}. Then $${a}x^2 + ${b}y^2 - z^2 = ${V}$.${V === 0 ? ` So $${abs[2]}^2 = ${a} \\cdot ${abs[0]}^2 + ${b} \\cdot ${abs[1]}^2$.` : ` That is $${a} \\cdot ${b}$.`}`;
};

// who objects
export const PLACES = [0, 2, 3, 5, 7, 11, 13, 17, 19, 23, 29];
const split = (n, p) => { let v = 0; while (n % p === 0) (n /= p), v++; return [v, n]; };
export const objects = (a, b, p) => {
  if (p === 0) return a < 0 && b < 0;
  const [i, u] = split(a, p), [j, w] = split(b, p);
  if (p === 2) { const e = (x) => (mod(x, 4) === 1 ? 0 : 1), o = (x) => ([1, 7].includes(mod(x, 8)) ? 0 : 1); return (e(u) * e(w) + i * o(w) + j * o(u)) % 2 === 1; }
  let s = (i * j * (p - 1)) / 2; if (j % 2 && !isSquareMod(u, p)) s++; if (i % 2 && !isSquareMod(w, p)) s++; return s % 2 === 1;
};
export const objectors = (a, b) => PLACES.filter((p) => objects(a, b, p));
export const term = (a, x) => `${a === 1 ? "" : a === -1 ? "-" : a}${x}^2`;
export const objectSay = (a, b) => { const o = objectors(a, b), eq = `$z^2 = ${term(a, "x")}${b > 0 ? "+" : ""}${term(b, "y")}$`, w = o.map((p) => (p ? `$${p}$` : "the size")); return o.length ? `To ${eq} ${w.length === 2 ? w.join(" and ") : `${w.slice(0, -1).join(", ")} and ${w.at(-1)}`} object. That makes $${o.length}$.` : `To ${eq} nobody objects.`; };

// paper in space
export const perpendicular = ([p, q, r]) => { const v = p || q ? [q, -p, 0] : [1, 0, 0], g = gcd(gcd(v[0], v[1]), v[2]); return v.map((x) => x / g || 0); };
export const cross = ([a, b, c], [d, e, f]) => [b * f - c * e || 0, c * d - a * f || 0, a * e - b * d || 0];
export const norm = (v) => v.reduce((s, x) => s + x * x, 0);
export const sheet = (u) => { const v = perpendicular(u); return { v, w: cross(u, v), k: norm(u) }; };
export const spaceSay = (u) => { if (!norm(u)) return "With three zeros there is no rectangle."; const { v, w, k } = sheet(u), t = (x) => `$(${x.join(", ")})$`, l = (x) => (isSquare(x) ? `${Math.sqrt(x)}` : `\\sqrt{${x}}`); return `The sides are ${t(v)} and ${t(w)}, with the lengths $${l(norm(v))}$ and $${l(norm(w))}$. The format is $1 : ${l(k)}$.`; };

// every clock
export const rootOf = (n) => { for (let x = 0; x < n; x++) if (mod(mod(x * x - 2, n) * mod(x * x - 17, n) * mod(x * x - 34, n), n) === 0) return x; };
export const everySay = (n) => { const x = rootOf(n), f = [2, 17, 34].map((c) => x * x - c), g = f.map((v) => gcd(v, n)), one = g.findIndex((v) => v === n), P = f[0] * f[1] * f[2]; return `For $n = ${n}$ take $x = ${x}$. The product is $${P} = ${n} \\cdot ${P < 0 ? `(${P / n})` : P / n}$. ${one >= 0 ? `The factor $x^2 - ${[2, 17, 34][one]}$ alone is enough.` : "No factor alone is enough here."}`; };
/** Which of 2, 17, 34 is a square modulo n. */
export const which = (n) => [2, 17, 34].map((c) => isSquareMod(c, n));
