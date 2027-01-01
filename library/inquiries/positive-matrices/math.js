// The mathematics of the pieces, without a page.
export const say = (x, d = 3) => (Number.isInteger(x) && d === 0 ? String(x) : x.toFixed(d)).replace("-", "−");
/** A number with d places, and "about" before it if it is rounded. */
export const about = (x, d) => `${Math.abs(x - +x.toFixed(d)) < 1e-12 ? "" : "about "}$${say(x, d)}$`;
export const whole = (x) => String(x).replace(/\B(?=(\d{3})+(?!\d))/g, "\\,");
export const log2 = Math.log2, PHI = (1 + Math.sqrt(5)) / 2;
/** Chances that look like chance and are the same each time. */
export const dice = (seed) => () => (seed = (seed * 48271) % 2147483647) / 2147483647;

// Rows without neighbouring ones.
export const fib = (n) => { let a = 1, b = 2; for (let k = 0; k < n; k++) [a, b] = [b, a + b]; return a; };
/** How often somebody who writes from the left had a choice. */
export const choices = (row) => row.filter((_, i) => !i || !row[i - 1]).length;
export function sayRow(row, refused) {
  if (refused) return "**Not allowed.** Two ones would stand side by side.";
  const n = row.length, c = choices(row), ones = row.filter(Boolean).length;
  return `${ones} of your ${n} signs ${ones === 1 ? "is a one" : "are ones"}. Written from the left, you had a choice ${c} times, and ${n - c === 1 ? "once" : `${n - c} times`} the $0$ was forced.`;
}

// Rules by blocks of three signs: `off` holds the forbidden ones, 0 to 7.
export const BLOCKS = [0, 1, 2, 3, 4, 5, 6, 7], name = (b, m = 3) => b.toString(2).padStart(m, "0");
/** Arrows from the last two signs to the next two: block xyz leads from xy to yz. */
export const arrows = (off) => BLOCKS.filter((b) => !off.includes(b)).map((b) => [b >> 1, b & 3, b]);
export function count(off, n) {
  if (n < 3) return 2 ** n;
  let w = [1, 1, 1, 1];
  for (let k = 2; k < n; k++) { const z = [0, 0, 0, 0]; for (const [i, j] of arrows(off)) z[i] += w[j]; w = z; }
  return w.reduce((s, x) => s + x, 0);
}
/** The largest eigenvalue: for each group of connected places by repeated steps. */
export function growth(off) {
  const e = arrows(off), to = [0, 1, 2, 3].map((i) => { const s = new Set(); let l = [i]; while (l.length) l = e.filter(([a, b]) => l.includes(a) && !s.has(b) && s.add(b)).map(([, b]) => b); return s; });
  let best = 0;
  for (const i of [0, 1, 2, 3]) {
    if (!to[i].has(i)) continue;
    const g = [0, 1, 2, 3].filter((j) => to[i].has(j) && to[j].has(i));
    let v = [0, 0, 0, 0].map((_, j) => (g.includes(j) ? 1 : 0)), r = 1;
    for (let k = 0; k < 400; k++) { const w = [...v]; for (const [a, b] of e) if (g.includes(a) && g.includes(b)) w[a] += v[b]; r = Math.max(...w); v = w.map((x) => x / r); }
    best = Math.max(best, r - 1);
  }
  return best;
}
export function sayRule(off) {
  const l = growth(off), c = [4, 5, 6, 10, 20].map((n) => count(off, n)), f = off.length ? `Forbidden: ${off.map((b) => name(b)).join(", ")}. ` : "Nothing is forbidden. ";
  const list = `For $4$, $5$, $6$, $10$ and $20$ signs there are ${c.slice(0, 4).map((x) => `$${whole(x)}$`).join(", ")} and $${whole(c[4])}$ rows. `;
  if (!l) return `${f}${list}**No round trip is left, so the rows come to an end.**`;
  if (Math.abs(l - 1) < 1e-9) return `${f}${list}The growth is $1$, so the freedom is $0$ bits for each sign.`;
  return `${f}${list}The growth is ${Math.abs(l - 2) < 1e-9 ? "$2$" : about(l, 4)}, so each sign carries ${about(log2(l), 3)} bits.`;
}

// Two bits on three signs.
export const MACHINE = { P: [["000", "P"], ["000", "Q"], ["010", "P"], ["010", "Q"]], Q: [["100", "P"], ["100", "Q"], ["001", "P"], ["101", "P"]] };
/** The words for the bits, and one more word, so that the last pair can be read. */
export function encode(bits) {
  let at = "P"; const words = [];
  for (let i = 0; i < bits.length; i += 2) { const [w, to] = MACHINE[at][2 * bits[i] + bits[i + 1]]; words.push(w); at = to; }
  return [...words, MACHINE[at][0][0]].join("").split("").map(Number);
}
const from = (w) => (["000", "010"].includes(w) ? "P" : ["100", "001", "101"].includes(w) ? "Q" : "");
/** The bits again, or null where nothing can be read. */
export function decode(signs) {
  const w = []; for (let i = 0; i < signs.length; i += 3) w.push(signs.slice(i, i + 3).join(""));
  return w.slice(0, -1).flatMap((x, i) => {
    const next = from(w[i + 1]), second = next ? +(next === "Q") : null;
    if (x === "001") return [1, 0];
    if (x === "101") return [1, 1];
    return from(x) ? [+(x === "010"), second] : [null, null];
  });
}
export function sayDisc(bits, signs, scratched) {
  const back = decode(signs), bad = back.filter((b, i) => b !== bits[i]).length, ones = signs.some((s, i) => s && signs[i + 1]);
  if (!scratched.length) return "The lower row is read from the signs alone, and it is the upper one. No two ones stand side by side. Now scratch a sign.";
  return `${scratched.length === 1 ? "One sign is" : `${scratched.length} signs are`} scratched. ${bad ? `${bad} of the ${bits.length} bits ${bad === 1 ? "is" : "are"} read wrongly or not at all.` : "All bits are still read correctly."}${ones ? " Two ones stand side by side now, so a reader notices that something is wrong." : ""}`;
}

// The writer with a coin.
const s2 = (p) => (p > 0 ? p * log2(1 / p) : 0);
export const surprise = (p) => (s2(p) + s2(1 - p)) / (1 + p);
export function coinRow(p, n, seed = 11) { const r = dice(seed), row = []; for (let i = 0; i < n; i++) row.push(row[i - 1] ? (r(), 0) : +(r() < p)); return row; }
export const sayCoin = (p) => `After a $0$ the coin gives a $1$ with the chance $${say(p, 2)}$. In the long run ${about((100 * p) / (1 + p), 1)} percent of the signs are ones, and the mean surprise is ${about(surprise(p), 6)} bits for each sign. The ceiling is ${about(log2(PHI), 6)}. The slider goes in steps of $0.01$, so it only comes near to the best coin.`;

// One of all allowed rows, each with the same chance.
export const RULES = { apart: [3, 6, 7], late: [1], both: [0, 7] };
/** The chance of a one at each of the n places. */
export function ones(off, n) {
  const e = arrows(off), fwd = [[1, 1, 1, 1]], bwd = [[1, 1, 1, 1]];
  for (let k = 2; k < n; k++) {
    const f = [0, 0, 0, 0], b = [0, 0, 0, 0];
    for (const [i, j] of e) (f[j] += fwd.at(-1)[i]), (b[i] += bwd.at(-1)[j]);
    fwd.push(f); bwd.push(b);
  }
  // fwd[k][q]: rows of k + 2 signs that end with q; bwd[k][q]: ways to go on from q by k signs
  const all = fwd.at(-1).reduce((s, x) => s + x, 0), at = (k, bit) => [0, 1, 2, 3].reduce((s, q) => s + ((q >> bit) & 1 ? fwd[k][q] * bwd[n - 2 - k][q] : 0), 0) / all;
  return [at(0, 1), ...Array.from({ length: n - 1 }, (_, k) => at(k, 0))];
}
export const sayMiddle = (off, n, i) => `There are $${whole(count(off, n))}$ allowed rows. In ${about(100 * ones(off, n)[i - 1], 2)} percent of them there is a one at the place ${i}.`;

// Prices: a pair of ones has the weight t.
export const rho = (t) => (1 + t + Math.sqrt((1 - t) ** 2 + 4)) / 2;
/** The freest writer for the weight t: chances after 0 and after 1, share of ones, share of pairs, surprise. */
export function priced(t) {
  const r = rho(t), v = [1, r - 1], p = [v[1] / r, t / r], s = p[0] / (1 + p[0] - p[1]);
  return { p, ones: s, pairs: s * p[1], surprise: (1 - s) * (s2(p[0]) + s2(1 - p[0])) + s * (s2(p[1]) + s2(1 - p[1])) };
}
export function pricedRow(t, n, seed = 5) { const { p } = priced(t), r = dice(seed), row = []; for (let i = 0; i < n; i++) row.push(+(r() < p[row[i - 1] ?? 0])); return row; }
export function sayPrice(t) {
  const w = priced(t);
  return `${t === 0 ? "A pair of ones is forbidden." : t === 1 ? "A pair of ones costs nothing." : t < 1 ? `Each pair of ones has the weight $${say(t, 3)}$, so it costs ${about(-log2(t), 2)} bits.` : `Each pair of ones has the weight $${say(t, 3)}$, so it is rewarded with ${about(log2(t), 2)} bits.`} The growth is ${about(rho(t), 3)}. In the rows of the best writer there is a pair at ${about(100 * w.pairs, 3)} percent of the places, and each sign has the mean surprise ${about(w.surprise, 3)}.`;
}

// Two kinds of brackets.
const MATE = { "(": ")", "[": "]", ")": "(", "]": "[" };
/** The same row in a mirror. */
export const mirrored = (row) => [...row].reverse().map((x) => MATE[x]);
/** A row of n brackets by the writer from the left, or in a mirror by the one from the right. `seed` is a number, or dice that go on from row to row. */
export function brackets(n, seed, mirror) {
  const r = typeof seed === "function" ? seed : dice(seed), open = [], row = [];
  for (let i = 0; i < n; i++) {
    const x = Math.floor(3 * r()), c = r() < 0.5 ? ")" : "]";
    if (x < 2) { open.push("(["[x]); row.push("(["[x]); } else row.push(open.length ? MATE[open.pop()] : c);
  }
  return mirror ? mirrored(row) : row;
}
export function fits(row) { const open = []; for (const x of row) if ("([".includes(x)) open.push(x); else if (open.length && MATE[open.pop()] !== x) return false; return true; }
/** Opening brackets minus closing ones, for each beginning of the row. It can be negative. */
export const heights = (row) => row.reduce((h, x) => [...h, h.at(-1) + ("([".includes(x) ? 1 : -1)], [0]);
export function sayBrackets(row, mirror) {
  const o = row.filter((x) => "([".includes(x)).length;
  return `${mirror ? "The writer from the right" : "The writer from the left"}: of ${row.length} brackets ${o} are opening and ${row.length - o} are closing. The line shows opening brackets minus closing ones, so it can also fall below its beginning.`;
}

// Sheets without neighbouring ones.
const states = (m, ring) => Array.from({ length: 2 ** m }, (_, x) => x).filter((x) => !(x & (x >> 1)) && !(ring && m > 1 && x & 1 && x >> (m - 1)));
const seen = new Map();
/** The growth of a strip of the width m, or of a tube with the circumference m. */
export function strip(m, ring = false) {
  const key = `${m}${ring}`;
  if (seen.has(key)) return seen.get(key);
  const s = states(m, ring), next = s.map((x) => s.flatMap((y, j) => (x & y ? [] : [j])));
  let v = s.map(() => 1), r = 1;
  for (let k = 0; k < 90; k++) { const w = next.map((l, i) => v[i] + l.reduce((a, j) => a + v[j], 0)); r = Math.max(...w); v = w.map((x) => x / r); }
  seen.set(key, r - 1);
  return r - 1;
}
export const between = (k) => [strip(2 * k) / strip(2 * k - 1), strip(2 * k, true) ** (1 / (2 * k))];
/** The same growth between two fractions of whole numbers, [[p, q], [p, q]]: for a positive column v the growth lies between the least and the greatest (Tv)_i / v_i. */
function enclosed(m, ring = false) {
  const s = states(m, ring), next = s.map((x) => s.flatMap((y, j) => (x & y ? [] : [j]))), step = (v) => next.map((l) => l.reduce((a, j) => a + v[j], 0n));
  let v = s.map(() => 1n);
  for (let k = 0; k < 34; k++) v = step(v);
  const w = step(v);
  let lo = 0, hi = 0;
  w.forEach((x, i) => { if (x * v[lo] < w[lo] * v[i]) lo = i; if (x * v[hi] > w[hi] * v[i]) hi = i; });
  return [[w[lo], v[lo]], [w[hi], v[hi]]];
}
const kept = new Map();
/** Two whole numbers of millionths with kappa between them, calculated without rounding except outwards. */
export function millionths(k) {
  if (kept.has(k)) return kept.get(k);
  const M = 10n ** 6n, [[p, q]] = enclosed(2 * k), [, [r, t]] = enclosed(2 * k - 1), [, [x, y]] = enclosed(2 * k, true), e = BigInt(2 * k);
  const down = (p * t * M) / (q * r), fits = (c) => c ** e * y >= x * M ** e;
  let up = BigInt(Math.round(between(k)[1] * 1e6));
  while (!fits(up)) up++;
  while (fits(up - 1n)) up--;
  kept.set(k, [down, up]);
  return [down, up];
}
export function saySheet(k) {
  const [down, up] = millionths(k).map((c) => (Number(c) / 1e6).toFixed(6));
  return `Strips of the widths ${2 * k - 1} and ${2 * k} give the bound $${down}$ from below. A tube with the circumference ${2 * k} gives $${up}$ from above. The number $\\kappa$ lies between them.`;
}
