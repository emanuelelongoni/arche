// The mathematics of the pieces, without a page.
export const gcd = (a, b) => (b ? gcd(b, a % b) : Math.abs(a));
const neg = (x) => `${x}`.replace("-", "−");
const fr = (a, b) => (b === 1 ? `${a}` : `${a < 0 ? "-" : ""}\\frac{${Math.abs(a)}}{${b}}`);

// survey: everything in ten-thousandths of one half, so that the edges are whole numbers
export const PRINT = { 2: ["44", 8700, 8900], 3: ["44.2", 8830, 8850], 4: ["44.19", 8837, 8839] };
/** The k with k/n in the band of the printed share. */
export const fits = (n, d) => { const [, lo, hi] = PRINT[d], out = []; for (let k = 0; k <= n; k++) if (20000 * k >= lo * n && 20000 * k < hi * n) out.push(k); return out; };
export const surveySay = (n, d) => {
  const f = fits(n, d), name = `$${PRINT[d][0]}$ per cent`;
  if (!f.length) return `With $${n}$ people no share is printed as ${name}.`;
  return f.length === 1 ? `With $${n}$ people: $${f[0]}$ of them said yes, and the share $\\frac{${f[0]}}{${n}}$ is printed as ${name}.` : `With $${n}$ people several shares are printed as ${name}: from $\\frac{${f[0]}}{${n}}$ to $\\frac{${f.at(-1)}}{${n}}$.`;
};

// cone: edges in hundredths
export const simplest = (lo, hi) => { for (let q = 1; q <= 100; q++) { const p = Math.max(1, Math.ceil((lo * q) / 100)); if (100 * p <= hi * q) return [p, q]; } };
export const lit = (lo, hi, Q, P) => { const out = []; for (let q = 1; q <= Q; q++) for (let p = 1; p <= P; p++) if (100 * p >= lo * q && 100 * p <= hi * q) out.push([p, q]); return out; };
export const coneSay = (lo, hi) => { const [p, q] = simplest(lo, hi), t = (x) => (x / 100).toFixed(2); return `From $${t(lo)}$ to $${t(hi)}$ the simplest fraction is $${fr(p, q)}$. In the beam no point has fewer than $${q}$ step${q > 1 ? "s" : ""} to the right, and none has fewer than $${p}$ up.`; };

// clock
export const M = 1009, N = 22, HIDDEN = [78, 655, 97];
export const hand = (r, b) => { const x = (r * b) % M; return x > M / 2 ? x - M : x; };
export const clockSay = (r, b) => { const a = hand(r, b), n = `After $${b}$ jump${b > 1 ? "s" : ""}`; return Math.abs(a) <= N ? `${n} the hand stands $${Math.abs(a)}$ hours ${a < 0 ? "before" : "after"} the top. So $${r}$ is the remainder of $${fr(a / gcd(a, b), b / gcd(a, b))}$.` : `${n} the hand stands $${Math.abs(a)}$ hours ${a < 0 ? "before" : "after"} the top. That is too far away.`; };

// inverse: last digits with BigInt, first digits as numbers
const mod = (x, m) => ((x % m) + m) % m;
export const lastSteps = (a) => { const A = BigInt(a); let x = BigInt([1, 3, 7, 9].find((d) => (d * a) % 10 === 1)), k = 1; const out = [[x, k]]; for (let i = 0; i < 3; i++) { k *= 2; x = mod(x * (2n - A * x), 10n ** BigInt(k)); out.push([x, k]); } return out; };
export const START = { 3: 0.3, 7: 0.1, 9: 0.1, 11: 0.1, 13: 0.1 };
export const firstSteps = (a) => { let x = START[a]; const out = [x]; for (let i = 0; i < 3; i++) out.push((x = x * (2 - a * x))); return out; };
/** How many digits after the point agree with 1/a. */
export const agree = (x, a) => { const s = x.toFixed(12), t = (Math.floor(1e12 / a) / 1e12).toFixed(12); let n = 0; while (n < 12 && s[n + 2] === t[n + 2]) n++; return n; };
export const inverseSay = (a, i) => { const [x, k] = lastSteps(a)[i], y = firstSteps(a)[i]; const p = BigInt(a) * x; return `$${a} \\cdot ${x} = ${p}$ ends in $1$${k > 1 ? ` after $${k - 1}$ zero${k > 2 ? "s" : ""}` : ""}. And $${a} \\cdot ${+y.toFixed(8)} = ${(a * y).toFixed(8)}$.`; };

// two
export const B = (() => { const b = [1, 0.5]; for (let m = 2; m < 14; m++) { let s = 0; for (let i = 1; i < m; i++) s += b[i] * b[m - i]; b.push(-s / 2); } return b; })();
/** S_n(7/9) exactly, as [numerator, denominator]. */
export const sum = (n) => { let p = 0n; const D = 9n ** BigInt(n) * 4n ** BigInt(n); for (let i = 0; i <= n; i++) p += (BigInt(B[i] * 4 ** i) * 4n ** BigInt(n - i) * 7n ** BigInt(i) * 9n ** BigInt(n - i)); return [p, D]; };
export const sevens = (x) => { let v = 0; while (x % 7n === 0n) (x /= 7n), v++; return v; };
export const home = (n) => { const [p, q] = sum(n); return { value: Number((p * 10n ** 15n) / q) / 1e15, gap: Math.abs(Number(((3n * p - 4n * q) * 10n ** 15n) / (3n * q)) / 1e15), plus: sevens(3n * p + 4n * q), minus: sevens(3n * p - 4n * q) }; };
export const twoSay = (n) => { const h = home(n); return `$S_{${n}} = ${h.value.toFixed(6)}\\dots$ lies $${h.gap.toFixed(6)}$ away from $\\frac43$. The numerator of $S_{${n}} + \\frac43$ contains $${h.plus}$ seven${h.plus > 1 ? "s" : ""}, that of $S_{${n}} - \\frac43$ contains none.`; };

// guess: quadratic equations with coefficients up to 20
export const SECRET = ["4342585459", "1415926535", "3189750324"];
const square = (d) => d >= 0 && Number.isInteger(Math.sqrt(d));
const H = 20, ALL = (() => { const out = []; for (let a = 1; a <= H; a++) for (let b = -H; b <= H; b++) for (let c = -H; c <= H; c++) { const D = b * b - 4 * a * c; if (D > 0 && !square(D) && gcd(gcd(a, b), c) === 1) { const r = Math.sqrt(D); for (const x of [(-b - r) / (2 * a), (-b + r) / (2 * a)]) if (x > 0 && x < 1) out.push([x, a, b, c]); } } return out; })();
export const HOW_MANY = ALL.length;
export const pass = (which, d) => { const n = +SECRET[which].slice(0, d); return ALL.filter(([x]) => Math.floor(x * 10 ** d) === n); };
export const equation = ([, a, b, c]) => { const t = (k, x) => (k ? `${k < 0 ? "-" : "+"}${Math.abs(k) === 1 && x ? "" : Math.abs(k)}${x}` : ""); return `${a === 1 ? "" : a}x^2${t(b, "x")}${t(c, "")} = 0`; };
export const guessSay = (which, d) => { const n = pass(which, d).length, w = `$0.${SECRET[which].slice(0, d)}\\dots$`; return n === 0 ? `No equation has a solution that begins with ${w}` : n === 1 ? `One equation has a solution that begins with ${w}` : `$${n}$ equations have a solution that begins with ${w}`; };

// carry: pairs of numbers as fractions p/q between -1/2 and 1/2, or up to 1 for the usual digits
export const PAIRS = [[[1n, 3n], [1n, 6n], "\\frac13 + \\frac16"], [[2n, 7n], [1n, 7n], "\\frac27 + \\frac17"], [[1n, 3n], [1n, 15n], "\\frac13 + \\frac1{15}"]];
export const PLACES = 9;
export const usual = ([p, q], n = PLACES) => { const out = []; let r = p; for (let i = 0; i < n; i++) { r *= 10n; out.push(Number(r / q)); r %= q; } return out; };
/** The nearest whole number each time: digits from -5 to 5. */
export const signed = ([p, q], n = PLACES) => { const out = []; let r = p; for (let i = 0; i < n; i++) { r *= 10n; let d = (2n * r + q) / (2n * q); if (2n * r + q < 0n && (2n * r + q) % (2n * q)) d -= 1n; if (d > 5n) d = 5n; out.push(Number(d)); r -= d * q; } return out; };
export const addSigned = (x, y) => { const t = x.map((a, i) => (a + y[i] > 5 ? 1 : a + y[i] < -5 ? -1 : 0)); return { first: t[0], digits: x.map((a, i) => a + y[i] - 10 * t[i]).map((r, i) => (i + 1 < x.length ? r + t[i + 1] : null)) }; };
/** The digits of the sum that are certain after k usual digits of both: [before the point, after ...]. */
export const certain = (i, k) => { const [x, y] = PAIRS[i].map((f) => (Array.isArray(f) ? usual(f, k) : 0)); const whole = (d) => d.reduce((s, c) => s * 10 + c, 0), lo = whole(x) + whole(y), a = `${lo}`.padStart(k + 1, "0"), b = `${lo + 2}`.padStart(k + 1, "0"); let n = 0; while (n <= k && a[n] === b[n]) n++; return a.slice(0, n); };
export const signedKnown = (i, k) => { const x = signed(PAIRS[i][0], k), y = signed(PAIRS[i][1], k), s = addSigned(x, y); return [s.first, ...s.digits.slice(0, k - 1)]; };
export const carrySay = (i, k) => { const c = certain(i, k).length, s = signedKnown(i, k).length; return `After $${k}$ digit${k > 1 ? "s" : ""} of both numbers: with the usual digits $${c}$ digit${c === 1 ? "" : "s"} of the sum ${c === 1 ? "is" : "are"} certain, with signed digits $${s}$.`; };
export { neg };
