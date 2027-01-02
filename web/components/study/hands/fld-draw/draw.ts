export type P = [number, number];

/** The first digits of a number that goes on, cut off and not rounded. */
export const digits = (x: number, n = 3) => {
  const s = Math.abs(x).toFixed(12);
  return `${x < 0 ? "−" : ""}${s.slice(0, s.length - 12 + n)}…`;
};

/** The real solutions of x² − s x + q = 0, the smaller one first. */
export const pair = (s: number, q: number) => {
  const d = s * s - 4 * q;
  return d < 0 ? [] : d === 0 ? [s / 2] : [(s - Math.sqrt(d)) / 2, (s + Math.sqrt(d)) / 2];
};

const gcd = (a: number, b: number): number => (b ? gcd(b, a % b) : Math.abs(a));
const phi = (n: number) => Array.from({ length: n }, (_, k) => k + 1).filter((k) => gcd(k, n) === 1).length;

/** What the three procedures show after n rounds, the number that they approach, and the degree over the rational numbers of what is shown. */
export const TARGETS = [
  { name: "∛2", goal: Math.cbrt(2), at: (n: number) => 2 ** ((1 - 4 ** -n) / 3), degree: (n: number) => 4 ** n, own: 3 },
  {
    name: "cos 20°",
    goal: Math.cos(Math.PI / 9),
    at: (n: number) => Math.cos((Math.PI / 9) * (1 - 4 ** -n)),
    // The angle is the part (4^n − 1)/(18·4^n) of a full turn, and a cosine of the part k/m in lowest terms has degree φ(m)/2.
    degree: (n: number) => {
      const [k, m] = [4 ** n - 1, 18 * 4 ** n];
      const b = m / gcd(k, m);
      return b <= 2 ? 1 : phi(b) / 2;
    },
    own: 3,
  },
  { name: "1/3", goal: 1 / 3, at: (n: number) => (1 - 4 ** -n) / 3, degree: () => 1, own: 1 },
];

/** Rational roots of a monic polynomial with whole coefficients, given from the constant one upwards. */
export const wholeRoots = (c: number[]) => {
  const at = (x: number) => c.reduceRight((s, k) => s * x + k, 0);
  const out: number[] = [];
  const far = 1 + Math.max(...c.slice(0, -1).map(Math.abs));
  for (let x = -far; x <= far; x++) if (at(x) === 0) out.push(x);
  return out;
};

/** The cubic that belongs to X⁴ + aX³ + bX² + cX + d, from the constant coefficient upwards. */
export const cubic = (a: number, b: number, c: number, d: number) => [-(a * a * d - 4 * b * d + c * c), a * c - 4 * d, -b, 1];

/** Real roots by bisection between the turning points, each once. */
export const realRoots = (c: number[]): number[] => {
  const n = c.length - 1;
  const at = (x: number) => c.reduceRight((s, k) => s * x + k, 0);
  if (n === 1) return [-c[0] / c[1]];
  const turns = realRoots(c.slice(1).map((k, i) => k * (i + 1)));
  const far = 1 + Math.max(...c.slice(0, -1).map((k) => Math.abs(k / c[n])));
  const marks = [-far, ...turns, far];
  const out: number[] = turns.filter((x) => Math.abs(at(x)) < 1e-9);
  for (let i = 0; i + 1 < marks.length; i++) {
    let [l, r] = [marks[i], marks[i + 1]];
    if (Math.abs(at(l)) < 1e-9 || Math.abs(at(r)) < 1e-9 || at(l) * at(r) > 0) continue;
    for (let k = 0; k < 80; k++) {
      const m = (l + r) / 2;
      if (at(m) * at(l) > 0) l = m;
      else r = m;
    }
    out.push((l + r) / 2);
  }
  return out.sort((x, y) => x - y);
};

/** The corners that one meets from corner 1 if one multiplies by m again and again, together with their mirror images. */
export const family = (p: number, m: number) => {
  const out = new Set<number>();
  for (let k = 1; !out.has(k); k = (k * m) % p) {
    out.add(k);
    out.add(p - k);
  }
  return [...out].sort((a, b) => a - b);
};
/** The sum of twice the first coordinates, each mirror pair counted once. */
export const sum = (p: number, set: number[]) => set.reduce((s, k) => s + Math.cos((2 * Math.PI * k) / p), 0);

/** The mirror image of a point at the line y = t x + u. */
export const mirror = ([x, y]: P, t: number, u: number): P => {
  const w = (2 * (t * x - y + u)) / (1 + t * t);
  return [x - t * w, y + w];
};

export const meet = (a: P, b: P, c: P, d: P): P | null => {
  const [r, s] = [
    [b[0] - a[0], b[1] - a[1]],
    [d[0] - c[0], d[1] - c[1]],
  ];
  const det = r[0] * s[1] - r[1] * s[0];
  if (Math.abs(det) < 1e-9) return null;
  const t = ((c[0] - a[0]) * s[1] - (c[1] - a[1]) * s[0]) / det;
  return [a[0] + t * r[0], a[1] + t * r[1]];
};
