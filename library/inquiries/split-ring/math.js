// The mathematics of "Equal to its own square", without any drawing.
export const gcd = (a, b) => (b ? gcd(b, a % b) : a < 0 ? -a : a);
const mod = (a, n) => ((a % n) + n) % n;

// ---- endings ---- digits are kept from the right: digits[0] is the last one
export const ending = (digits) => digits.reduceRight((s, d) => s * 10n + BigInt(d), 0n);
export const keeps = (digits) => { const x = ending(digits), t = 10n ** BigInt(digits.length); return (x * x - x) % t === 0n; };
export const write = (digits) => [...digits].reverse().join("");
export function squareTail(digits) { const x = ending(digits), k = digits.length; return String((x * x) % 10n ** BigInt(k)).padStart(k, "0"); }
/** The digit that has to stand in front, so that the longer ending keeps itself. */
export const nextDigit = (digits) => Array.from({ length: 10 }, (_, d) => d).find((d) => keeps([...digits, d]));
export const endingSays = (digits) => (keeps(digits) ? `The square of a number with this ending has the same ending.${digits.length >= 12 ? " It goes on like this, but the sheet is full." : " Put a digit in front."}` : `The square ends in $${squareTail(digits)}$, and not in $${write(digits)}$. Take the first digit away again.`);

// ---- two clocks ----
export const PAIRS = [[3, 4], [4, 6], [5, 7], [6, 9], [10, 12]];
export function tableSays(m, n, k) {
  const g = gcd(m, n), all = (m * n) / g;
  if (!k) return "The table is empty. The first number is $0$.";
  const last = k - 1;
  return k < all ? `The number $${last}$ shows $${last % m}$ on the clock with $${m}$ hours and $${last % n}$ on the one with $${n}$.`
    : g === 1 ? `All $${all}$ places are taken, each once. The number $${all}$ comes back to the corner.`
    : `The number $${all}$ comes back to the corner. Only $${all}$ of the $${m * n}$ places are ever taken.`;
}

// ---- the walk x -> x^2 + 1 ----
export const NUMBERS = [[2021n, 43n], [7171n, 101n], [39203n, 197n], [99400891n, 9967n]];
export const bgcd = (a, b) => { a = a < 0n ? -a : a; while (b) [a, b] = [b, a % b]; return a; };
export const step = (x, n) => (x * x + 1n) % n;
/** After i rounds: the slow walker at x_i, the fast one at x_2i. */
export const walkers = (n, rounds) => { let a = 2n % n, b = a; for (let i = 0; i < rounds; i++) a = step(a, n), b = step(step(b, n), n); return [a, b]; };
export function walkSays(n, rounds) {
  if (!rounds) return "Both walkers stand at $2$.";
  const [a, b] = walkers(n, rounds), d = b - a, g = bgcd(d, n);
  const s = `After $${rounds}$ ${rounds === 1 ? "round" : "rounds"} they stand at $${a}$ and $${b}$.`;
  return g === 1n ? `${s} The difference and $${n}$ have no common divisor.` : g === n ? `${s} They have met, and nothing is learned.` : `${s} The difference and $${n}$ have the common divisor $${g}$, and $${n} = ${g} \\cdot ${n / g}$.`;
}
/** The walk on the clock of a divisor p: [the places, where it closes]. */
export function shadow(p) { const at = new Map(), list = []; let x = 2n % p; while (!at.has(x)) at.set(x, list.length), list.push(x), x = step(x, p); return [list, at.get(x)]; }

// ---- idempotents of a clock as corners of a cube ----
export const CLOCKS = [[12, [4, 3]], [30, [2, 3, 5]], [360, [8, 9, 5]], [210, [2, 3, 5, 7]]];
/** For each subset of the parts, as a bit mask, the element that is 1 on these parts and 0 on the others. */
export const corners = (n, parts) => Array.from({ length: 1 << parts.length }, (_, s) => { for (let e = 0; ; e++) if (parts.every((q, i) => e % q === ((s >> i) & 1) % q)) return e; });
export const both = (n, e, f) => mod(e * f, n);
export const either = (n, e, f) => mod(e + f - 2 * e * f, n);
export const atLeast = (n, e, f) => mod(e + f - e * f, n);
export const WAYS = [["$ef$", both], ["$e + f - ef$", atLeast], ["$e + f - 2ef$", either]];
export const cubeSays = (n, e, f, w) => (e === null ? "Tap two of the numbers." : f === null ? `$e = ${e}$. And the second one?` : `$e = ${e}$ and $f = ${f}$ give $${WAYS[w][1](n, e, f)}$ modulo $${n}$, and this is its own square again.`);

// ---- repairing ----
export const repair = (x) => 3 * x * x - 2 * x * x * x;
export function repairSays(x) {
  const list = [x]; for (let i = 0; i < 4; i++) list.push(repair(list.at(-1)));
  let y = x; for (let i = 0; i < 400 && Math.abs(y) < 1e6; i++) y = repair(y);
  const end = Math.abs(y) > 1e5 || Number.isNaN(y) ? "This runs away." : Math.abs(x - 0.5) < 1e-9 ? "It stays at $\\frac12$." : Math.abs(y) < 1e-6 ? "It goes to $0$." : Math.abs(y - 1) < 1e-6 ? "It goes to $1$." : "It neither settles nor runs away.";
  return `$${list.map((v) => (Math.abs(v) > 999 ? "\\dots" : v.toFixed(4).replace(/^-0\.0000$/, "0.0000"))).filter((v, i, a) => v !== "\\dots" || a[i - 1] !== "\\dots").join(",\\ ")}$. ${end}`;
}

// ---- the turning line ----
/** k half turns on the way round. After the angle a the arrow points in the direction k a / 2. */
export const bandSays = (k, a) => {
  const back = Math.abs(a - 360) < 0.5;
  if (!back) return `After $${Math.round(a)}^\\circ$ of the way the line has turned by $${Math.round((k * a) / 2)}^\\circ$.`;
  return k % 2 ? "The line is back where it was. The arrow points the other way." : "The line is back where it was, and so is the arrow.";
};
