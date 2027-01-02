// The mathematics of "Nets on square paper", without any drawing. A dot is a pair [x, y].
const mod = (a, n) => ((a % n) + n) % n;
export const area = ([a, b]) => a * a + b * b;
export const times = ([a, b], [c, d]) => [a * c - b * d, a * d + b * c];
export const plus = ([a, b], [c, d]) => [a + c, b + d];
export const inNet = (p, z) => { const [u, v] = times(p, [z[0], -z[1]]), n = area(z); return u % n === 0 && v % n === 0; };
/** One corner for each net with one dot in n: a > 0, b >= 0. */
export const nets = (n) => { const out = []; for (let a = 1; a * a <= n; a++) { const b = Math.round(Math.sqrt(n - a * a)); if (a * a + b * b === n) out.push([a, b]); } return out; };
/** Divisors that leave 1 on division by 4, minus those that leave 3. */
export const weigh = (n) => { let s = 0; for (let d = 1; d <= n; d += 2) if (n % d === 0) s += d % 4 === 1 ? 1 : -1; return s; };
export const netSays = (z) => (!z ? "Tap a dot." : area(z) === 1 ? "All dots are coloured." : `The pattern is a net of squares with the area $${z[0] ** 2} + ${z[1] ** 2} = ${area(z)}$. One dot in $${area(z)}$ is coloured.`);
export const allSays = (n) => { const k = nets(n).length; return `One dot in $${n}$: ${k === 0 ? "there is no such net." : k === 1 ? "there is one such net." : `there are $${k}$ such nets.`}`; };

// ---- the circle ----
export const netsUpTo = (N) => { let s = 0; for (let n = 1; n <= N; n++) s += nets(n).length; return s; };
export function circleSays(r) { const N = r * r, s = netsUpTo(N); return `There are $${4 * s + 1}$ dots up to the distance $${r}$, so $${s}$ nets with an area up to $${N}$. The average is $${s} : ${N} = ${(s / N).toFixed(4)}$.`; }

// ---- base -1 + i ----
export const BASE = [-1, 1];
export const power = (k) => { let p = [1, 0]; for (let i = 0; i < k; i++) p = times(p, BASE); return p; };
export const value = (digits) => digits.reduce((s, d, k) => (d ? plus(s, power(k)) : s), [0, 0]); // digits[0] stands on the right
export const show = ([a, b]) => (!b ? `${a}` : `${a ? a : ""}${b > 0 ? (a ? " + " : "") : a ? " - " : "-"}${Math.abs(b) === 1 ? "" : Math.abs(b)}i`);
export function digitsOf(z) { const out = []; let [x, y] = z; while (x || y) { const d = mod(x + y, 2); out.push(d); [x, y] = [(-(x - d) + y) / 2, (-(x - d) - y) / 2]; } return out; }
export const word = (digits) => { const w = [...digits].reverse().join("").replace(/^0+/, ""); return w || "0"; };
export const lampSays = (digits) => `$${word(digits)}$ is the dot $${show(value(digits))}$.`;

// ---- the dragon ----
export const dragon = (k) => { let s = [[0, 0]]; for (let j = 0; j < k; j++) { const p = power(j); s = [...s, ...s.map((z) => plus(z, p))]; } return s; };
export const dragonSays = (k, copies) => (copies ? `Copies shifted by the net of $${show(power(k))}$. No dot is missing, and none is taken twice.` : `The $${2 ** k}$ ${k ? "dots" : "dot"} with at most $${k}$ ${k === 1 ? "digit" : "digits"}.`);

// ---- messages on a clock with 13 hours ---- the dot x + yi shows the hour x + 5y
export const DIAMOND = []; for (let y = 2; y >= -2; y--) for (let x = -2; x <= 2; x++) if (Math.abs(x) + Math.abs(y) <= 2) DIAMOND.push([x, y]);
export const hour = ([x, y]) => mod(x + 5 * y, 13);
export const WEIGHTS = [1, 2, 4], PUSHES = [[1, 0], [0, 1], [-1, 0], [0, -1]], ARROWS = ["right", "up", "left", "down"];
export const sum = (m) => mod(m.reduce((s, h, j) => s + WEIGHTS[j] * h, 0), 13);
/** A received message of hours, its sent form, and where the error is: [place, push]. */
export const MAIL = [[3, 7, 1, 0], [11, 2, 0, 3], [6, 6, 2, 1], [0, 9, 1, 2], [12, 4, 2, 2]].map(([a, b, place, push]) => { const c = mod(-(a + 2 * b) * 10, 13), sent = [a, b, c], got = sent.map((h, j) => (j === place ? mod(h + hour(PUSHES[push]), 13) : h)); return { sent, got, place, push }; });
export function mailSays(k, place, push) {
  const { got } = MAIL[k], s = `$${got[0]} + 2 \\cdot ${got[1]} + 4 \\cdot ${got[2]} = ${got[0] + 2 * got[1] + 4 * got[2]}$`, left = sum(got);
  if (place === null || push === null) return `The sum is ${s}. It leaves $${left}$ on division by $13$, and not $0$.`;
  const back = got.map((h, j) => (j === place ? mod(h - hour(PUSHES[push]), 13) : h)), now = sum(back);
  return now ? `If sign $${place + 1}$ was pushed ${ARROWS[push]}, the message was $${back.join(", ")}$. Its sum leaves $${now}$. That cannot be.` : `Sign $${place + 1}$ was pushed ${ARROWS[push]}. The message was $${back.join(", ")}$, and its sum leaves $0$.`;
}

// ---- triangle paper ---- the dot h + k w with w = a sixth of a turn
export const SHELLS = [[1, 0], [1, 1], [2, 0], [2, 1], [1, 2], [3, 0], [2, 2], [3, 1], [4, 0]];
export const T = ([h, k]) => h * h + h * k + k * k;
export const shellSays = (s) => `The large triangle has the area of $${s[0]}^2 + ${s[0]} \\cdot ${s[1]} + ${s[1]}^2 = ${T(s)}$ small ${T(s) === 1 ? "one" : "ones"}. A shell of $20$ such triangles has $${10 * T(s) + 2}$ knots: $12$ with five neighbours and $${10 * (T(s) - 1)}$ with six.`;
