// The mathematics of "Five equal pieces", without any drawing.
export const gcd = (a, b) => (b ? gcd(b, a % b) : a < 0 ? -a : a);
/** A fraction [a, b] in lowest terms with b > 0. */
export const low = ([a, b]) => { const g = gcd(a, b) * (b < 0 ? -1 : 1); return [a / g || 0, b / g]; };
export const plus = ([a, b], [c, d]) => low([a * d + c * b, b * d]);
export const tex = (f) => { const [a, b] = low(f); return b === 1 ? `${a}` : `${a < 0 ? "-" : ""}\\frac{${Math.abs(a)}}{${b}}`; };
export const plain = (f) => { const [a, b] = low(f); return b === 1 ? `${a}` : `${a}/${b}`; };
/** How often p divides the fraction; Infinity for 0. */
export function times([a, b], p = 2) { if (!a) return Infinity; let k = 0; while (a % p === 0) (a /= p), k++; while (b % p === 0) (b /= p), k--; return k; }

// ---- five pieces ---- E = (e, 0), F = (1, f), M on the line from D = (0, 1) to F
export function five(e, f, m) { const c = ((1 - e) * f) / 2, rest = 1 - e / 2 - (1 - f) / 2 - c; return [e / 2, c, (1 - f) / 2, m * rest, (1 - m) * rest]; }
export const range = (l) => Math.max(...l) - Math.min(...l);
export function fiveSays(e, f, m) { const r = range(five(e, f, m)); return `The largest piece exceeds the smallest by $${r.toFixed(3)}$.${r < 0.0235 ? " It hardly gets any better." : r < 0.03 ? " That is close." : ""}`; }

// ---- signs ---- s[k - 1] = 1, -1 or 0 for the term 1/k
export const TERMS = 12;
export const sum = (s) => s.reduce((t, v, i) => plus(t, [v, i + 1]), [0, 1]);
export function signsSays(s) {
  if (s.every((v) => !v)) return "Nothing is left. Take some terms.";
  const t = sum(s), k = -times(t);
  return `The sum is $${tex(t)}$. ${t[1] === 1 ? "That is a whole number." : k > 0 ? `The denominator is divisible by $${2 ** k}$${k < 3 ? "" : ", the highest power of two that occurs"}.` : "The denominator is odd."}`;
}

// ---- a fraction with the denominator 60, and its parts ----
export const parts60 = (n) => [[(3 * n) % 4, 4], [(2 * n) % 3, 3], [(3 * n) % 5, 5]];
export function apartSays(n) { const p = parts60(n), t = p.reduce(plus, [0, 1]), w = plus([n, 60], [-t[0], t[1]])[0]; return `$${n === 0 ? "0" : `\\frac{${n}}{60}`} = ${p.map(([a, b]) => (a ? `\\frac${a}${b}` : "0")).join(" + ")}${w ? ` - ${-w}` : ""}$`; }

// ---- three colours ---- a point is [x, y] with fractions
/** 0 red, 1 green, 2 blue, by the prime p. */
export function colour([x, y], p = 2) { const a = times(x, p), b = times(y, p); return a > 0 && b > 0 ? 0 : a <= b ? 1 : 2; }
export const COLOURS = ["red", "green", "blue"];
const minus = (u, [a, b]) => plus(u, [-a, b]), mul = ([a, b], [c, d]) => low([a * c, b * d]);
/** Twice the area of a triangle, with the sign. */
export const twice = ([P, Q, R]) => minus(mul(minus(Q[0], P[0]), minus(R[1], P[1])), mul(minus(R[0], P[0]), minus(Q[1], P[1])));
export const area = (T) => { const [a, b] = twice(T); return low([Math.abs(a), 2 * b]); };
export function triangleSays(T) {
  if (T.length < 3) return ["Tap three points.", "Tap two more points.", "Tap one more point."][T.length];
  const a = area(T), c = new Set(T.map((P) => colour(P))).size;
  return `${c === 3 ? "Three colours." : c === 2 ? "Two colours." : "One colour."} ${a[0] ? `The area is $${tex(a)}$. In lowest terms the denominator is ${a[1] % 2 ? "odd" : "even"}.` : "The three points lie on a line."}`;
}

// ---- six pieces with two inner corners ---- corners on a net with step 1/6
export const STEP = 6;
export const SIX = ["ABP", "BQP", "BCQ", "CDP", "CPQ", "DAP"];
export const corners = (P, Q) => ({ A: [0, 0], B: [STEP, 0], C: [STEP, STEP], D: [0, STEP], P, Q });
const pt = ([x, y]) => [low([x, STEP]), low([y, STEP])];
export function cut(P, Q) { const c = corners(P, Q); return SIX.map((name) => { const T = [...name].map((k) => pt(c[k])), t = twice(T); return { name, colours: T.map((X) => colour(X)), area: low([t[0], 2 * t[1]]) }; }); }
export const allowed = (P, Q) => cut(P, Q).every((t) => t.area[0] > 0);
export const rainbow = (t) => new Set(t.colours).size === 3;
export function cutSays(P, Q) { const n = cut(P, Q).filter(rainbow).length; return `${["No piece has", "One piece has", "Two pieces have", "Three pieces have", "Four pieces have", "Five pieces have", "Six pieces have"][n]} corners of three colours.`; }

// ---- denominators of series ---- coefficients of x^0 ... x^12
export const PRIMES = [2, 3, 5, 7, 11, 13];
const power = (p, q) => { const l = [[1, 1]]; for (let n = 1; n <= 12; n++) { const [a, b] = l[n - 1]; l.push(low([a * (p - (n - 1) * q), b * (q * n)])); } return l; };
export const SERIES = {
  sqrt: ["$\\sqrt{1 + x}$", power(1, 2)],
  cube: ["$\\sqrt[3]{1 + x}$", power(1, 3)],
  geo: ["$\\frac6{6 - x}$", Array.from({ length: 13 }, (_, n) => [1, 6 ** n])],
  exp: ["$e^x$", (() => { const l = [[1, 1]]; for (let n = 1; n <= 12; n++) l.push([1, l[n - 1][1] * n]); return l; })()],
  ln: ["$-\\ln(1 - x)$", Array.from({ length: 13 }, (_, n) => (n ? [1, n] : [0, 1]))],
};
export const inDenominator = (f, p) => Math.max(0, f[0] ? -times(f, p) : 0);
export function seriesSays(key) {
  const c = SERIES[key][1];
  const terms = c.slice(0, 5).map((f, n) => [f, n]).filter(([f]) => f[0]).map(([f, n], i) => { const [a, b] = f, v = b === 1 && Math.abs(a) === 1 && n ? "" : tex([Math.abs(a), b]); return `${a < 0 ? " - " : i ? " + " : ""}${v}${n ? (n > 1 ? `x^${n}` : "x") : ""}`; }).join("");
  return `$${terms} ${"+"} \\cdots$`;
}
