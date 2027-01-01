// The arithmetic behind the pieces, and the sentences that they say.
// A polynomial in x and y is a Map from "a,b" to a number of the field, without zeros.

/** Fractions of whole numbers of any size. */
const gcd = (a, b) => {
  a = a < 0n ? -a : a;
  b = b < 0n ? -b : b;
  while (b) [a, b] = [b, a % b];
  return a;
};
export const Q = {
  of: (n, d = 1n) => {
    n = BigInt(n);
    d = BigInt(d);
    const g = gcd(n, d) || 1n, s = d < 0n ? -1n : 1n;
    return [(s * n) / g, (s * d) / g];
  },
  add: (a, b) => Q.of(a[0] * b[1] + b[0] * a[1], a[1] * b[1]),
  mul: (a, b) => Q.of(a[0] * b[0], a[1] * b[1]),
  neg: (a) => [-a[0], a[1]],
  inv: (a) => Q.of(a[1], a[0]),
  zero: (a) => a[0] === 0n,
};
/** Numbers on the clock p, for a prime p with (p - 1)² ≤ 2⁵³ - 1, so that every product of two remainders is exact. */
export const clock = (p) => {
  const of = (n) => ((n % p) + p) % p;
  const pow = (a, e) => (e ? (e % 2 ? (a * pow(a, e - 1)) % p : pow((a * a) % p, e / 2)) : 1);
  return { of, add: (a, b) => (a + b) % p, mul: (a, b) => (a * b) % p, neg: (a) => of(-a), inv: (a) => pow(a, p - 2), zero: (a) => a === 0 };
};
/** Polynomials over the field F. */
export const poly = (F) => {
  const put = (m, k, c) => {
    const v = m.has(k) ? F.add(m.get(k), c) : c;
    F.zero(v) ? m.delete(k) : m.set(k, v);
  };
  const make = (terms) => {
    const m = new Map();
    for (const [c, a, b] of terms) put(m, `${a},${b}`, F.of(c));
    return m;
  };
  const add = (f, g, c = F.of(1)) => {
    const m = new Map(f);
    for (const [k, v] of g) put(m, k, F.mul(v, c));
    return m;
  };
  const times = (f, g) => {
    const m = new Map();
    for (const [k, v] of f) for (const [l, w] of g) {
      const [a, b] = k.split(",").map(Number), [c, d] = l.split(",").map(Number);
      put(m, `${a + c},${b + d}`, F.mul(v, w));
    }
    return m;
  };
  /** p with f and g in the places of x and y. */
  const into = (p, f, g) => {
    const up = (h) => {
      const all = [make([[1, 0, 0]])];
      return (n) => {
        while (all.length <= n) all.push(times(all[all.length - 1], h));
        return all[n];
      };
    };
    const X = up(f), Y = up(g);
    let out = new Map();
    for (const [k, v] of p) {
      const [a, b] = k.split(",").map(Number);
      out = add(out, times(X(a), Y(b)), v);
    }
    return out;
  };
  const top = (f) => [...f.keys()].map((k) => k.split(",").map(Number)).reduce((s, t) => (larger(t, s) ? t : s));
  const scaled = (f, c, a, b) => new Map([...f].map(([k, v]) => {
    const [i, j] = k.split(",").map(Number);
    return [`${i + a},${j + b}`, F.mul(v, c)];
  }));
  /** What is left of h after taking away multiples of the polynomials in G: no term of it is a multiple of a largest term. */
  const rest = (h, G) => {
    const tops = G.map(top);
    let left = new Map();
    h = new Map(h);
    while (h.size) {
      const t = top(h), k = t.join(), i = tops.findIndex((s) => s[0] <= t[0] && s[1] <= t[1]);
      if (i < 0) {
        left.set(k, h.get(k));
        h.delete(k);
      } else h = add(h, scaled(G[i], F.neg(F.mul(h.get(k), F.inv(G[i].get(tops[i].join())))), t[0] - tops[i][0], t[1] - tops[i][1]));
    }
    return left;
  };
  /** Polynomials of the ideal whose largest terms are the corners of all largest terms (Bruno Buchberger's method). */
  const corners = (S) => {
    let G = [];
    const wait = S.filter((f) => f.size);
    while (wait.length) {
      const r = rest(wait.pop(), G);
      if (!r.size) continue;
      const t = top(r);
      for (const g of G) {
        const s = top(g), a = Math.max(s[0], t[0]), b = Math.max(s[1], t[1]);
        if (a === s[0] + t[0] && b === s[1] + t[1]) continue;
        wait.push(add(scaled(r, F.inv(r.get(t.join())), a - t[0], b - t[1]), scaled(g, F.inv(g.get(s.join())), a - s[0], b - s[1]), F.of(-1)));
      }
      G.push(r);
    }
    G = G.filter((g, i) => !G.some((h, j) => {
      const s = top(h), t = top(g);
      return j !== i && s[0] <= t[0] && s[1] <= t[1] && (s.join() !== t.join() || j < i);
    }));
    return G;
  };
  return { make, add, times, into, top, rest, corners };
};
/** The order of the products of powers: by degree, then by the power of x. */
export const larger = ([a, b], [c, d]) => a + b > c + d || (a + b === c + d && a > c);

/** A polynomial with fractions, in signs. */
export const show = (f) => {
  if (!f.size) return "0";
  const ks = [...f.keys()].map((k) => k.split(",").map(Number)).sort((s, t) => (larger(s, t) ? -1 : 1));
  return ks.map(([a, b], i) => {
    const [n, d] = f.get(`${a},${b}`), m = n < 0n ? -n : n;
    const pw = (l, e) => (e ? (e > 1 ? `${l}^{${e}}` : l) : "");
    const v = pw("x", a) + pw("y", b), c = d === 1n ? (m === 1n && v ? "" : `${m}`) : `\\frac{${m}}{${d}}`;
    return `${n < 0n ? (i ? " - " : "-") : i ? " + " : ""}${c}${v}`;
  }).join("");
};

const P = poly(Q);
/** Rules and conditions for the second chapter: name, f, g, p. */
export const cases = [
  { rule: "(x + y,\\ y)", p: P.make([[1, 2, 0]]), f: P.make([[1, 1, 0], [1, 0, 1]]), g: P.make([[1, 0, 1]]) },
  { rule: "(2x,\\ 4y)", p: P.make([[1, 0, 1], [-1, 2, 0]]), f: P.make([[2, 1, 0]]), g: P.make([[4, 0, 1]]) },
  { rule: "(x + 1,\\ y)", p: P.make([[1, 0, 1], [-1, 3, 0], [1, 1, 0]]), f: P.make([[1, 1, 0], [1, 0, 0]]), g: P.make([[1, 0, 1]]) },
  { rule: "(y,\\ x^2)", p: P.make([[1, 1, 0], [-1, 0, 1]]), f: P.make([[1, 0, 1]]), g: P.make([[1, 2, 0]]) },
];
/** The conditions p_0, p_1, ... up to the first that is not new, with this one. This is p_0 itself if it is 0. */
export const looks = ({ p, f, g }) => {
  const list = [p];
  if (!p.size) return list;
  for (;;) {
    const q = P.into(list[list.length - 1], f, g), fresh = P.rest(q, P.corners(list)).size > 0;
    list.push(q);
    if (!fresh) return list;
  }
};

/** The four rules of the first page, each with whole numbers over a common denominator. */
export const rules = [
  { name: "(x + 1,\\ y + 2x + 1)", curve: "y = x^2", start: [0n, 0n, 1n], next: ([x, y, d]) => [x + d, y + 2n * x + d, d], on: ([x, y, d]) => y * d === x * x },
  { name: "(x + 1,\\ y)", curve: "y = x(x-1)(x-2)(x-3)(x-4)", start: [0n, 0n, 1n], next: ([x, y, d]) => [x + d, y, d], on: ([x, y, d]) => y * d ** 4n === [0n, 1n, 2n, 3n, 4n].reduce((s, k) => s * (x - k * d), 1n) },
  { name: "(y,\\ x + y)", curve: "(y^2 - xy - x^2)^2 = 1", start: [0n, 1n, 1n], next: ([x, y, d]) => [y, x + y, d], on: ([x, y, d]) => (y * y - x * y - x * x) ** 2n === d ** 4n },
  { name: "\\bigl(\\tfrac{3x - 4y}5,\\ \\tfrac{4x + 3y}5\\bigr)", curve: "x^2 + y^2 = 1", start: [1n, 0n, 1n], next: ([x, y, d]) => [3n * x - 4n * y, 4n * x + 3n * y, 5n * d], on: ([x, y, d]) => x * x + y * y === d * d },
];
/** The part of the plane shown for each rule: left, right, lower and upper edge. */
const windows = [[-1.5, 6.5, -4, 40], [-0.8, 8.5, -5, 5], [-3, 14, -3, 20], [-1.75, 1.75, -1.26, 1.26]];
export const place = (i, x, y) => {
  const [a, b, c, d] = windows[i];
  return [(500 * (x - a)) / (b - a), 360 - (360 * (y - c)) / (d - c)];
};
/** The curves as chains of points. */
export const drawn = (i) => {
  const [a, b, c, d] = windows[i], run = (f, from, to, n = 400) => Array.from({ length: n + 1 }, (_, k) => f(from + ((to - from) * k) / n));
  if (i === 0) return [run((x) => [x, x * x], a, b)];
  if (i === 1) return [run((x) => [x, x * (x - 1) * (x - 2) * (x - 3) * (x - 4)], -0.3, 4.3)];
  if (i === 3) return [run((t) => [Math.cos(t), Math.sin(t)], 0, 2 * Math.PI)];
  // y² - xy - x² = s means (y - x/2)² = 5x²/4 + s: two real y where the right side is positive, one where it is 0, none where it is negative
  const y = (x, s, e) => [x, x / 2 + e * Math.sqrt(Math.max(0, 1.25 * x * x + s))], w = Math.sqrt(0.8);
  return [run((x) => y(x, 1, 1), a, b), run((x) => y(x, 1, -1), a, b), [...run((x) => y(x, -1, 1), b, w).slice(0, -1), ...run((x) => y(x, -1, -1), w, b)], [...run((x) => y(x, -1, 1), a, -w).slice(0, -1), ...run((x) => y(x, -1, -1), -w, a)]];
};
const cut = (s) => (s.length > 14 ? `${s.slice(0, 5)}\\ldots${s.slice(-4)}` : s);
export const coord = (n, d) => (d === 1n ? cut(`${n}`) : `${n < 0n ? "-" : ""}\\tfrac{${cut(`${n < 0n ? -n : n}`)}}{${cut(`${d}`)}}`);
export const orbitWords = (i, k, v) => {
  const [x, y, d] = v;
  return `Look number ${k}: the point is at $\\left(${coord(x, d)},\\ ${coord(y, d)}\\right)$, and it is ${rules[i].on(v) ? "on the curve" : "**not** on the curve"}.`.replace("**not**", "<strong>not</strong>");
};

/** The game with crossings. */
export const gone = (named, [a, b]) => named.some(([c, d]) => a >= c && b >= d);
export const left = (named) => {
  const a = Math.min(...named.filter((s) => !s[1]).map((s) => s[0])), b = Math.min(...named.filter((s) => !s[0]).map((s) => s[1]));
  if (!Number.isFinite(a) || !Number.isFinite(b)) return Infinity;
  let n = 0;
  for (let i = 0; i < a; i++) n += Math.min(b, ...named.filter((s) => s[0] <= i).map((s) => s[1]));
  return n;
};
export const boardWords = (named) => {
  const n = named.length, l = left(named), mv = `${n} ${n === 1 ? "move" : "moves"}`;
  if (!n) return "Everything is still there.";
  if (l === 0) return `${mv}, and nothing is left. The game is over.`;
  return `${mv}. ${l === Infinity ? "Infinitely many crossings are left" : `${l} ${l === 1 ? "crossing is" : "crossings are"} left`}.`;
};
/** The longest game with a limit, as far as it is known here: 2^(m+2) - m - 3. Exact for the small m used here, up to 51. */
export const record = (m) => 2 ** (m + 2) - m - 3;
export const slowWords = (m, named) => {
  const n = named.length, l = left(named), mv = `${n} ${n === 1 ? "move" : "moves"}`;
  if (l === 0) return `The game is over after ${mv}. ${n === record(m) ? `No game with $m = ${m}$ is longer.` : "It can be longer."}`;
  return `${n ? `${mv}. ` : ""}Now the sum may be at most $${m + n}$.`;
};

/** Equations at hidden points on the clock 101. */
export const F = clock(101);
export const D = poly(F);
export const throwDice = (points, rnd) => {
  // a random polynomial of degree at most 4, corrected so that it is 0 at the points (at most 5 different ones: then each correction is a product of at most four linear factors, and the degree is at most 4)
  const lag = points.map((p) => points.reduce((f, q) => {
    if (q === p) return f;
    const v = p[0] !== q[0] ? [F.inv(F.of(p[0] - q[0])), 1, 0, q[0]] : [F.inv(F.of(p[1] - q[1])), 0, 1, q[1]];
    return D.times(f, D.make([[v[0], v[1], v[2]], [-v[0] * v[3], 0, 0]]));
  }, D.make([[1, 0, 0]])));
  const terms = [];
  for (let a = 0; a <= 4; a++) for (let b = 0; a + b <= 4; b++) terms.push([rnd(101), a, b]);
  let f = D.make(terms);
  points.forEach((p, i) => (f = D.add(f, lag[i], F.neg(value(f, p)))));
  return f;
};
export const value = (f, [x, y]) => {
  let s = 0;
  for (const [k, c] of f) {
    const [a, b] = k.split(",").map(Number);
    let t = c;
    for (let i = 0; i < a; i++) t = (t * x) % 101;
    for (let i = 0; i < b; i++) t = (t * y) % 101;
    s = (s + t) % 101;
  }
  return s;
};
export const diceWords = (n, free, same) => {
  const f = free === Infinity ? "Infinitely many crossings are free" : `${free} ${free === 1 ? "crossing is" : "crossings are"} free`;
  return n ? `${n} ${n === 1 ? "equation" : "equations"}. ${f}.${same ? " The last throw said nothing new." : ""}` : "No equation yet. Every crossing is free.";
};

/** The equations y(x - 3) = 0 and y(x² + y² - 25) = 0: what one choice of factors gives. */
export const pieceWords = {
  "0,0": "$y = 0$ and $y = 0$: the whole axis.",
  "0,1": "$y = 0$ and $x^2 + y^2 = 25$: the two points $(5, 0)$ and $(-5, 0)$. They lie on the axis already.",
  "1,0": "$x = 3$ and $y = 0$: the point $(3, 0)$. It lies on the axis already.",
  "1,1": "$x = 3$ and $x^2 + y^2 = 25$: the two points $(3, 4)$ and $(3, -4)$. They are new.",
};
export const cutEnd = "All four choices are done. The solutions fall into three pieces: the axis and two single points.";
export const looksWords = (n, fresh) => (fresh ? `$p_{${n}}$ asks for something new.` : `$p_{${n}}$ says nothing new. ${n === 1 ? "One look suffices" : `${n} looks suffice`}, and the matter is settled.`);
export const timesWords = (p, n) => {
  const on = Array.from({ length: n + 1 }, (_, i) => i).filter((i) => holds(i, p));
  return `Up to time $${n}$ the condition held at ${on.length ? on.map((i) => `$${i}$`).join(", ") : "no time"}.`;
};

/** Reactions [taken, given] of the piece "back", and the corners of what is bad at once. */
export const vessels = [
  { name: "$2A \\to B$, $B \\to 3A$", bad: "five $A$", all: [[[2, 0], [0, 1]], [[0, 1], [3, 0]]], start: [[5, 0]] },
  { name: "$2A \\to B$, $B \\to A$", bad: "three $B$", all: [[[2, 0], [0, 1]], [[0, 1], [1, 0]]], start: [[0, 3]] },
  { name: "$A + B \\to 2B$", bad: "four $B$", all: [[[1, 1], [0, 2]]], start: [[0, 4]] },
];
export const lowest = (S) => S.filter((s, i) => !S.some((t, j) => j !== i && t[0] <= s[0] && t[1] <= s[1] && (t.join() !== s.join() || j < i)));
export const before = ([u, v], t) => [0, 1].map((i) => Math.max(u[i], t[i] - v[i] + u[i]));
/** The corners after one more step back. */
export const back = (all, S) => lowest([...S, ...all.flatMap((r) => S.map((t) => before(r, t)))]).sort((s, t) => t[0] - s[0]);
export const backWords = (k, S, over) => `${k === 0 ? "Bad at once" : `Dangerous within ${k} ${k === 1 ? "step" : "steps"}`}: everything from $${S.map((s) => `(${s.join(", ")})`).join(",\\ ")}$ on.${over ? " The last step added nothing. It is over." : ""}`;

/** Is (1 + t)^n = t^n + 1 on the clock p? */
export const holds = (n, p) => {
  if (n === 0) return false;
  let row = [1];
  for (let k = 0; k < n; k++) row = [1, ...row.slice(1).map((c, i) => (c + row[i]) % p), 1];
  return row.slice(1, -1).every((c) => c === 0);
};
