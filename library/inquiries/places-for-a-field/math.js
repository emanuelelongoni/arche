// The calculations behind the pieces, apart from drawing, so that check.mjs can test them.

/** Ada: x^3 = x + 1. Ben: y^3 = y^2 + 1. A number is three bits: 1, x, x^2. */
export const mul = (rule) => (a, b) => {
  let r = 0;
  for (let i = 0; i < 3; i++) if ((b >> i) & 1) r ^= a << i;
  for (let i = 4; i >= 3; i--) if ((r >> i) & 1) r ^= (8 | rule) << (i - 3);
  return r;
};
export const ADA = mul(0b011), BEN = mul(0b101);
export const word = (a, l) => [a & 4 && `${l}^2`, a & 2 && l, a & 1 && "1"].filter(Boolean).join(" + ") || "0";
/** The dictionary that follows from x -> b. */
export const dictionary = (b) => Array.from({ length: 8 }, (_, a) => (a & 1 ? 1 : 0) ^ (a & 2 ? b : 0) ^ (a & 4 ? BEN(b, b) : 0));
export const wrong = (b) => {
  const d = dictionary(b), out = [];
  for (let u = 0; u < 8; u++) for (let v = 0; v < 8; v++) if (d[ADA(u, v)] !== BEN(d[u], d[v])) out.push([u, v]);
  return out;
};
export const dictionarySays = (b) => {
  const w = wrong(b), d = dictionary(b);
  if (!w.length) return "All $64$ products are right.";
  const [u, v] = w[0], t = (a) => `(${word(a, "x")})`;
  return `$${64 - w.length}$ of $64$ products are right. A wrong one: Ada has $${t(u)}${t(v)} = ${word(ADA(u, v), "x")}$, in Ben's words $${word(d[ADA(u, v)], "y")}$. Ben gets $${word(BEN(d[u], d[v]), "y")}$.`;
};

/** Polynomials, coefficients from low to high. */
const add = (a, b) => Array.from({ length: Math.max(a.length, b.length) }, (_, i) => (a[i] ?? 0) + (b[i] ?? 0));
export const value = (c, x) => c.reduceRight((s, a) => s * x + a, 0);
/** The equation 1 = k1 r + 1/(k2 r + 1/(... + 1/(kn r))), as a polynomial in r with positive first coefficient. */
export const equation = (k) => {
  let [n, d] = [[0, k.at(-1)], [1]];
  for (const c of k.slice(0, -1).reverse()) [n, d] = [add([0, ...n.map((v) => c * v)], d), n];
  const p = add(n, d.map((v) => -v)), s = p.at(-1) < 0 ? -1 : 1;
  return p.map((v) => s * v);
};
/** All roots, by Durand and Kerner. */
export const roots = (c) => {
  const n = c.length - 1, a = c.map((v) => v / c[n]), size = 1 + Math.max(...a.map(Math.abs));
  let z = Array.from({ length: n }, (_, i) => [size * 0.6 * Math.cos(2.1 * i + 0.4), size * 0.6 * Math.sin(2.1 * i + 0.4)]);
  const times = ([p, q], [u, v]) => [p * u - q * v, p * v + q * u], over = ([p, q], [u, v]) => [(p * u + q * v) / (u * u + v * v), (q * u - p * v) / (u * u + v * v)];
  for (let t = 0; t < 600; t++)
    z = z.map((x, i) => {
      const f = a.reduceRight((s, v) => { const m = times(s, x); return [m[0] + v, m[1]]; }, [0, 0]);
      const g = z.reduce((s, y, j) => (i === j ? s : times(s, [x[0] - y[0] || 1e-14, x[1] - y[1]])), [1, 0]), q = over(f, g);
      return [x[0] - q[0], x[1] - q[1]];
    });
  return z.map(([p, q]) => [p, Math.abs(q) < 1e-5 ? 0 : q]).sort((u, v) => u[0] - v[0] || u[1] - v[1]);
};
/** Each number as a fraction m/n: rows of n, m in a row. The rectangles [x, y, w, h] of a square with the side 1. */
export const tiles = (c, r) => {
  const out = [];
  let x = 0, y = 0, w = 1, h = 1;
  c.forEach(([m, n], i) => {
    const up = i % 2 === 0, side = up ? h : w, a = side / n, b = r * a;
    for (let u = 0; u < n; u++) for (let v = 0; v < m; v++) out.push(up ? [x + v * b, y + u * a, b, a] : [x + u * a, y + v * b, a, b]);
    if (up) (x += m * b), (w -= m * b);
    else (y += m * b), (h -= m * b);
  });
  return out;
};
const dec = (v, d = 4) => String(+v.toFixed(d)).replace("-", "-");
const show = (c) => c.map((a, k) => a && `${a < 0 ? "-" : "+"}${Math.abs(a) === 1 && k ? "" : Math.abs(a)}${k ? "r" : ""}${k > 1 ? `^${k}` : ""}`).reverse().filter(Boolean).join(" ").replace(/^\+/, "").replace(/([+-])(?=\S)/g, (s, a, i) => (i ? `${a} ` : a));
export const real = (k) => roots(equation(k)).filter((z) => z[1] === 0).map((z) => z[0]).filter((v, i, l) => !i || v - l[i - 1] > 1e-3);
export const stripsSay = (k, i) => {
  const s = real(k), e = `$${show(equation(k))} = 0$`;
  if (!s.length) return `The equation is ${e}. It has no real solution, so with these numbers no shape works.`;
  return `The equation is ${e}. ${s.length === 1 ? "One shape works" : `$${s.length}$ shapes work`}: $r = ${s.map((v) => dec(v)).join("$ and $r = ")}$. ${s.length > 1 ? `Drawn: $r = ${dec(s[i % s.length])}$.` : ""}`;
};

/** The shape q + sqrt 2, with q = h/2: 1 = r/(2q) + 1/(2q r/(q^2 - 2)). */
const gcd = (a, b) => (b ? gcd(b, a % b) : a);
const reduce = (m, n) => [m / gcd(m, n), n / gcd(m, n)];
export const cuts = (h) => (h * h > 8 ? [reduce(1, h), reduce(4 * h, h * h - 8)] : null);
export const cutsSay = (h) => {
  const q = h / 2, s = q - Math.SQRT2, c = cuts(h), n = c && c.reduce((t, [m, d]) => t + m * d, 0);
  return `The shape is $r = ${q} + \\sqrt2 = ${dec(q + Math.SQRT2)}$, its companion $${dec(s)}$. ${c ? `The square is cut into $${c[0][0] * c[0][1]} + ${c[1][0] * c[1][1]} = ${n}$ rectangles.` : "The companion is negative. No square can be cut."}`;
};

/** Squares of t + sqrt 2 and t - sqrt 2, for t = k/12, seen from both places. */
export const square = (k, s) => { const t = k / 12; return [(t + s * Math.SQRT2) ** 2, (t - s * Math.SQRT2) ** 2]; };
export const TARGET = [3 + Math.SQRT2, 3 - Math.SQRT2];
/** Is the target strictly between the two rays? */
export const between = (k) => square(k, 1)[1] / square(k, 1)[0] < TARGET[1] / TARGET[0];
export const quadrantSays = (k) => {
  const [m, n] = reduce(k, 12), t = n === 1 ? `${m}` : `\\frac{${m}}{${n}}`;
  const [a, b] = reduce(k * k + 288, 144), [c, d] = reduce(k, 6), f = (u, v) => (v === 1 ? `${u}` : `\\frac{${u}}{${v}}`);
  return `$\\left(${t} \\pm \\sqrt2\\right)^2 = ${f(a, b)} \\pm ${f(c, d) === "1" ? "" : f(c, d)}\\sqrt2$. ${between(k) ? "The point $3 + \\sqrt2$ lies between the rays." : "The point $3 + \\sqrt2$ lies outside."}`;
};

/** Posts: a + b sqrt 2 with 0 <= a - b sqrt 2 < 1, from the n-th on. */
export const next = ([a, b]) => (a - b * Math.SQRT2 < Math.SQRT2 - 1 ? [a + 2, b + 1] : [a + 1, b + 1]);
export const posts = (n) => { const out = [[0, 0]]; while (out.length < n) out.push(next(out.at(-1))); return out; };
export const POSTS = posts(400);
export const windowSays = (i) => {
  const [a, b] = POSTS[i], [c] = POSTS[i + 1], long = c - a === 2, other = Math.abs(a - b * Math.SQRT2);
  return `Post $${a}${b ? ` + ${b === 1 ? "" : b}\\sqrt2` : ""}$, in the other place $${dec(other, 3)}$. The next gap is ${long ? "long, $2 + \\sqrt2$" : "short, $1 + \\sqrt2$"}.`;
};
