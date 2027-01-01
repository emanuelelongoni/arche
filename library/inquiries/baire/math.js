// The mathematics of the pieces, without a page.

// ---- rows of digits: the pen ----
export const gcd = (a, b) => (b ? gcd(b, a % b) : a);
/** The first `n` fractions between 0 and 1 in the order 0, 1, 1/2, 1/3, 2/3, … */
export const fractions = (n) => {
  const out = [[0, 1], [1, 1]];
  for (let q = 2; out.length < n; q++) for (let p = 1; p < q; p++) if (gcd(p, q) === 1) out.push([p, q]);
  return out.slice(0, n);
};
/** All rows of digits of a reduced fraction p/q with safe integers 0 <= p <= q and q > 0, as functions of the place 0, 1, 2, … */
export const rowsOf = ([p, q]) => {
  if (p === q) return [() => 9];
  const known = [], Q = BigInt(q);
  let rest = BigInt(p); // whole numbers of any size, so that no division is rounded
  const at = (k) => {
    while (known.length <= k) known.push(Number((rest * 10n) / Q)), (rest = (rest * 10n) % Q);
    return known[k];
  };
  let d = q;
  for (const f of [2, 5]) while (d % f === 0) d /= f;
  if (p === 0 || d > 1) return [at];
  let last = 0; // the place of the last digit that is not 0
  for (let k = 0, r = BigInt(p); r; k++) (r = (r * 10n) % Q), (last = k);
  return [at, (k) => (k < last ? at(k) : k === last ? at(k) - 1 : 9)];
};
/** The simplest fraction between n/d and m/e, ends included: the smallest denominator, and then the smallest numerator. */
const simplest = (n, d, m, e) => {
  const w = n / d;
  if (w * d === n) return [w, 1n];
  if (m / e > w) return [w + 1n, 1n];
  const [q, p] = simplest(e, m - w * e, d, n - w * d);
  return [w * q + p, q];
};
/** The first fraction on the list that can still come out after these digits. */
export const firstLeft = (digits) => {
  const a = BigInt(`0${digits.join("")}`), t = 10n ** BigInt(digits.length);
  return simplest(a, t, a + 1n, t);
};
export const wishes = {
  fraction: "a fraction",
  seven: "no $7$ in the written row",
  root: "its square is $\\frac12$",
  again: "the $7$ again and again",
};
/** The next digit of the root of 1/2 after `digits`, or null if these are not its first digits. Exact, for any number of digits. */
const nextOfRoot = (digits) => {
  const n = BigInt(`0${digits.join("")}`), one = 100n ** BigInt(digits.length), below = (x, whole) => 2n * x * x < whole;
  if (!below(n, one) || below(n + 1n, one)) return null;
  return [9, 8, 7, 6, 5, 4, 3, 2, 1, 0].find((d) => below(10n * n + BigInt(d), 100n * one));
};
/** What I write after `digits`, as a list of digits. */
export const reply = (wish, digits) => {
  const k = digits.length;
  if (wish === "seven") return [7];
  if (wish === "root") {
    const next = nextOfRoot(digits);
    return [next === null ? 0 : (next + 1) % 10];
  }
  if (wish === "again") return [3, 3, 3];
  const [p, q] = firstLeft(digits), a = BigInt(`0${digits.join("")}`), t = p * 10n ** BigInt(k + 1), one = t / q;
  // the one or two rows of p/q, one place further than the digits that stand there
  const rows = one * q === t && p > 0n ? [one, one - 1n] : [one], bad = rows.filter((r) => r / 10n === a).map((r) => Number(r % 10n));
  return [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9].find((d) => !bad.includes(d))];
};
export const penWords = (wish, digits, turns) => {
  if (!turns) return "Write some digits, and hand over the pen.";
  if (wish === "seven") return "There is a $7$ now. Your wish is lost for ever, whatever you write.";
  if (wish === "root") return "One digit is wrong now, and it stays wrong. Your wish is lost for ever.";
  if (wish === "again") {
    const n = digits.filter((d) => d === 7).length;
    return `So far there ${n === 1 ? "is one $7$" : `are ${n || "no"} sevens`}. I cannot hinder you from writing another one.`;
  }
  const [p, q] = firstLeft(digits), long = String(q).length;
  return long < 8 ? `The first fraction on my list that can still come out is $${q === 1n ? p : `\\frac{${p}}{${q}}`}$. All before it are ruled out for ever.` : `All fractions whose denominators have fewer than ${long} digits are ruled out for ever. I go on with the next one.`;
};

// ---- ways out: the boxes ----
/** For a set and a beginning: "out" (no row of the set begins so), "never" (all rows that begin so belong to it) or "in". */
export const sets = {
  seven: { name: "no $7$", state: (d) => (d.includes(7) ? "out" : "in") },
  twins: { name: "no equal neighbours", state: (d) => (d.some((x, i) => i && d[i - 1] === x) ? "out" : "in") },
  two: { name: "at most two sevens", state: (d) => (d.filter((x) => x === 7).length > 2 ? "out" : "in") },
  four: { name: "a $4$ first, or no $7$", state: (d) => (d[0] === 4 ? "never" : d.includes(7) ? "out" : "in") },
};
/** So many digits the picture of the boxes takes. */
export const DEEP = 60;
export const zoomWords = (set, d) => {
  const s = sets[set].state(d), here = d.length ? `$0.${d.join("")}$` : "The empty beginning";
  if (s === "out") return `No row of the set begins with $0.${d.join("")}$. You are out, for good.`;
  if (s === "never") return `Every row that begins with ${here} belongs to the set. From here no way leads out. So the set is not thin.`;
  if (d.length >= DEEP) return `The picture stops at ${DEEP} digits. Go one digit back, or begin again. The row itself could go on.`;
  const ways = [...Array(10).keys()].filter((x) => sets[set].state([...d, x]) === "out").length;
  return `${here}: ${ways ? `${ways === 1 ? "one digit leads" : `${ways} digits lead`} out of the set at once.` : "no single digit leads out. Go on."}`;
};

// ---- plans ----
export const plans = {
  last: { name: "the last digit once more", says: (q) => [q.at(-1)] },
  all: { name: "everything once more", says: (q) => [...q] },
  seven: { name: "a $7$", says: () => [7] },
  next: { name: "the next digit, and $0$ after $9$", says: (q) => [(q.at(-1) + 1) % 10] },
};
/** For each beginning of the row: has the row gone on as the plan says? "yes", "no" or "open" (too early to say). */
export const followed = (plan, row) =>
  row.map((_, i) => {
    const said = plans[plan].says(row.slice(0, i + 1)), then_ = row.slice(i + 1, i + 1 + said.length);
    return then_.some((d, k) => d !== said[k]) ? "no" : then_.length === said.length ? "yes" : "open";
  });
export const planWords = (plan, row) => {
  if (!row.length) return "Write the digits of your row.";
  const f = followed(plan, row), yes = f.filter((x) => x === "yes").length, last = f.lastIndexOf("yes");
  if (!yes) return "So far your row has never gone on as the plan says. If it stays so, it comes out of no game with this plan.";
  return `Your row has gone on as the plan says ${yes === 1 ? "once" : yes === 2 ? "twice" : `${yes} times`}, the last time after $0.${row.slice(0, last + 1).join("")}$. If this was the last time for ever, the row comes out of no game with this plan.`;
};

// ---- arrows ----
/** The rings and the open chains of a set of arrows {from: to}; single numbers without an arrow are left out. */
export const walks = (to) => {
  const from = new Map([...to].map(([a, b]) => [b, a])), seen = new Set(), rings = [], chains = [];
  for (const a of to.keys()) if (!from.has(a)) {
    const w = [a];
    while (to.has(w.at(-1))) w.push(to.get(w.at(-1)));
    w.forEach((x) => seen.add(x)), chains.push(w);
  }
  for (const a of [...to.keys()].sort((x, y) => x - y)) if (!seen.has(a)) {
    const w = [];
    for (let x = a; !seen.has(x); x = to.get(x)) seen.add(x), w.push(x);
    rings.push(w);
  }
  return { rings, chains };
};
/** My turn: close the chains, give number `n` an arrow, and make one ring of new numbers of each length 1, …, n, as long as there is room. */
export const myArrows = (to, n, most) => {
  const t = new Map(to);
  for (const w of walks(t).chains) t.set(w.at(-1), w[0]);
  if (!t.has(n)) t.set(n, n);
  for (let l = 1; l <= n; l++) {
    const fresh = [];
    for (let x = 1; x <= most && fresh.length < l; x++) if (!t.has(x)) fresh.push(x);
    if (fresh.length === l) fresh.forEach((x, i) => t.set(x, fresh[(i + 1) % l]));
  }
  return t;
};
export const arrowWords = (to) => {
  const { rings, chains } = walks(to), many = (n, w) => `${n || "no"} ${w}${n === 1 ? "" : "s"}`;
  return `There ${rings.length === 1 ? "is" : "are"} ${many(rings.length, "ring")} and ${many(chains.length, "open chain")}.`;
};

// ---- two obliging drawings ----
export const byDigits = (a, b) => a !== b && Math.floor(Math.max(a, b) / 2 ** Math.min(a, b)) % 2 === 1;
export const isPrime = (n) => {
  if (n < 2) return false;
  for (let d = 2; d * d <= n; d++) if (n % d === 0) return false;
  return true;
};
const power = (b, e, m) => {
  let r = 1;
  for (b %= m; e; e = Math.floor(e / 2)) (e % 2 && (r = (r * b) % m)), (b = (b * b) % m);
  return r;
};
export const bySquares = (p, q) => p !== q && power(p, (q - 1) / 2, q) === 1;
export const drawings = {
  digits: { joined: byDigits, points: function* () { for (let n = 0; ; n++) yield n; } },
  primes: { joined: bySquares, points: function* () { for (let n = 5; ; n += 4) if (isPrime(n)) yield n; } },
};
/** The first `n` points of a drawing, for a whole number n from 0 on. */
export const firstPoints = (side, n) => {
  const out = [];
  if (n === 0) return out;
  for (const p of drawings[side].points()) if (out.push(p) === n) return out;
};
/** The first partner on the other side for `x`; `pairs` is a list of [digits, prime]. */
export const partner = (pairs, side, x, most = 400000) => {
  const me = side === "digits" ? 0 : 1, other = side === "digits" ? "primes" : "digits";
  const want = pairs.map((p) => drawings[side].joined(x, p[me])), theirs = pairs.map((p) => p[1 - me]);
  for (const y of drawings[other].points()) {
    if (y > most) return null;
    if (!theirs.includes(y) && theirs.every((t, i) => drawings[other].joined(y, t) === want[i])) return y;
  }
};

// ---- one series ----
export const GRID = 401;
export const xs = Array.from({ length: GRID }, (_, i) => i / (GRID - 1));
/** A smooth curve from (0, 0) through heights at 0.2, 0.4, 0.6, 0.8, 1 (a natural cubic spline). */
export const curve = (h) => {
  const y = [0, ...h], n = 5, w = 0.2, c = Array(6).fill(0), l = [1], mu = [0], z = [0];
  for (let i = 1; i < n; i++) (l[i] = 4 * w - w * mu[i - 1]), (mu[i] = w / l[i]), (z[i] = ((3 * (y[i + 1] - 2 * y[i] + y[i - 1])) / w - w * z[i - 1]) / l[i]);
  for (let i = n - 1; i > 0; i--) c[i] = z[i] - mu[i] * c[i + 1];
  return (x) => {
    const i = Math.min(4, Math.floor(x / w)), t = x - i * w, b = (y[i + 1] - y[i]) / w - (w * (c[i + 1] + 2 * c[i])) / 3;
    return y[i] + t * (b + t * (c[i] + (t * (c[i + 1] - c[i])) / (3 * w)));
  };
};
/**
 * Continue a sum that uses the powers up to x^m, with the values `s` on the points `at`, by powers from x^(m+1) on,
 * until it is within `eps` of the values `f` at all these points. With exact integrals the coefficients would be those of
 * the best mean square approximation by x^(m+1) times a polynomial, written with the polynomials that are perpendicular
 * for the weight x^(2m+2). Here the integrals are estimated by sums. Between the points nothing is checked.
 */
export const follow = (at, wt, s, f, m, eps, most) => {
  const b = 2 * m + 2, n = at.length, g = f.map((v, i) => v - s[i]), out = [...s];
  const L = at.map((x) => (x ? (m + 1) * Math.log(x) : -Infinity)), v0 = Array(n).fill(0), v1 = Array(n).fill(1);
  for (let j = 0; m + 1 + j <= most; j++) {
    const val = v1.map((v, i) => (L[i] < -700 ? 0 : v * Math.exp(L[i])));
    let c = 0;
    for (let i = 0; i < n; i++) c += wt[i] * val[i] * g[i];
    c *= 2 * j + b + 1;
    let worst = 0;
    for (let i = 0; i < n; i++) (out[i] += c * val[i]), (worst = Math.max(worst, Math.abs(out[i] - f[i])));
    if (worst <= eps) return { sum: out, m: m + 1 + j, worst };
    // the step from P_j to P_(j+1) of Jacobi's polynomials for (0, b) at 2x - 1
    const k = j + 1, a1 = 2 * k * (k + b) * (2 * k + b - 2), a2 = 2 * k + b - 1;
    for (let i = 0; i < n; i++) {
      const t = 2 * at[i] - 1;
      const next = k === 1 ? ((b + 2) * t - b) / 2 : (a2 * ((2 * k + b) * (2 * k + b - 2) * t - b * b) * v1[i] - 2 * (k - 1) * (k + b - 1) * (2 * k + b) * v0[i]) / a1;
      (v0[i] = v1[i]), (v1[i] = next);
      if (Math.abs(next) > 1e100) (v0[i] /= 1e100), (v1[i] /= 1e100), (L[i] += Math.log(1e100));
    }
  }
  return null;
};
/** Points and weights for estimating integrals over [0, 1]: n points that crowd at both ends, and the ends themselves with the weight 0, so that the sums are looked at there too. */
export const points = (n) => {
  const at = [], wt = [];
  for (let i = 0; i < n; i++) at.push((1 - Math.cos((Math.PI * (i + 0.5)) / n)) / 2), wt.push(0);
  // Fejér's rule on [0, 1]
  for (let i = 0; i < n; i++) {
    const th = (Math.PI * (i + 0.5)) / n;
    let w = 1;
    for (let k = 1; k <= n / 2; k++) w -= (2 * Math.cos(2 * k * th)) / (4 * k * k - 1);
    wt[i] = w / n;
  }
  return { at: [0, ...at, 1], wt: [0, ...wt, 0] };
};
export const EPS = 0.1, MOST = 4000;
export const seriesWords = (stages, failed) => {
  if (failed) return `I stopped looking at the power $x^{${MOST}}$. By the theorem finitely many further terms can follow this curve too, but this search has not found them. Begin again with an empty series, or try another curve.`;
  if (!stages.length) return "Shape the curve, then let the series follow it.";
  const [a, b] = stages.at(-1);
  return `The powers from $x^{${a}}$ to $x^{${b}}$ were added. I looked at more than two thousand points, both ends among them. There the sum is now within $\\frac1{10}$ of your curve. ${stages.length > 1 ? "The terms before them are still what they were." : "Shape another curve."}`;
};

// ---- the stick ----
export const LIMIT = 600;
export const firstPieces = [[0, 0.18], [0.8, 1]];
export const gaps = (list) => list.slice(1).map((p, i) => [list[i][1], p[0]]);
/** A gap narrower than a thousand-millionth stays as it is: the picture and the computer's numbers end there. */
export const lay = (list, g, part) => {
  const [a, b] = gaps(list)[g];
  if (b - a < 1e-9) return list;
  const r = ((1 - part) / 2) * (b - a);
  return [...list.slice(0, g + 1), [a + r, b - r], ...list.slice(g + 1)];
};
export const open = (list) => gaps(list).reduce((s, [a, b]) => s + b - a, 0);
/** A piece into every gap, as far as the picture goes: the new list, why not all gaps got one, and how many were too narrow. */
export const layAll = (list, part) => {
  const old = list;
  let i = gaps(list).length - 1, thin = 0;
  for (; i >= 0 && list.length < LIMIT; i--) {
    const next = lay(list, i, part);
    if (next === list) thin++;
    list = next;
  }
  return { list, why: i >= 0 ? "full" : old === list ? "narrow" : thin ? "some" : "", thin };
};
/** `why` tells why not everything was laid: "narrow", "some" (`thin` gaps were too narrow) or "full". */
export const cutWords = (list, touched, why, thin) => {
  const n = list.length;
  if (touched) return "This piece would touch its neighbours. Then each end of the gap would belong to two pieces.";
  if (why === "narrow") return `${n} pieces, and ${n - 1} gaps between them. What you pressed has become too narrow for this picture, but no gap is closed.`;
  if (why === "some") return `${n} pieces, and ${n - 1} gaps between them. ${thin === 1 ? "One gap was" : `${thin} gaps were`} too narrow for this picture and got no new piece. ${thin === 1 ? "It stays" : "They stay"} open.`;
  if (why === "full") return `This picture has reached its limit of ${n} pieces. There are ${n - 1} gaps, and not all of them got a new piece.`;
  const left = open(list) * 100;
  return `${n} pieces, and ${n - 1} ${n === 2 ? "gap" : "gaps"} between them. ${left < 0.01 ? "Less than $0.01$" : `About $${left.toFixed(left < 10 ? 2 : 0)}$`} hundredths of the stick are uncovered.`;
};
