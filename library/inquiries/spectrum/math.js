// The mathematics of "Red numbers, blue numbers", without any drawing.
export const gcd = (a, b) => (b ? gcd(b, a % b) : a < 0 ? -a : a);
const mod = (a, n) => ((a % n) + n) % n;

// ---- colouring 0 ... 35 ---- red: a Set of numbers
export const TOP = 35;
/** The first thing that is wrong: a reason in words, or null. */
export function wrong(red) {
  if (!red.has(0)) return "$0$ has to be red.";
  if (red.has(1)) return "$1$ has to be blue.";
  const list = [...red].filter((x) => x).sort((a, b) => a - b);
  for (const a of list) for (const b of list) if (a < b) { if (!red.has(b - a)) return `$${b}$ and $${a}$ are red, so $${b} - ${a} = ${b - a}$ has to be red too.`; if (a + b <= TOP && !red.has(a + b)) return `$${a}$ and $${b}$ are red, so $${a} + ${b} = ${a + b}$ has to be red too.`; }
  for (const a of list) if (2 * a <= TOP && !red.has(2 * a)) return `$${a}$ is red, so $2 \\cdot ${a} = ${2 * a}$ has to be red too.`;
  for (const a of list) for (let d = 2; d * d <= a; d++) if (a % d === 0 && !red.has(d) && !red.has(a / d)) return `$${a} = ${d} \\cdot ${a / d}$ is red, so $${d}$ or $${a / d}$ has to be red.`;
  return null;
}
export function colourSays(red) { const w = wrong(red); if (w) return w; const list = [...red].filter((x) => x).sort((a, b) => a - b); return list.length ? `Nothing is wrong. Red are the multiples of $${list[0]}$.` : "Nothing is wrong so far. Only $0$ is red."; }

// ---- the shapes with three dots ---- dots: [x, floor]; lines: pairs of indices, lower first
export const SHAPES = [
  ["apart", [[0, 0], [1, 0], [2, 0]], [], "the clock with $30$ hours", ["multiples of $2$", "multiples of $3$", "multiples of $5$"]],
  ["pair", [[0, 0], [0, 1], [1.6, 0]], [[0, 1]], "the pairs of a fraction with an odd denominator and any fraction", ["the first is $0$", "the first is even", "the second is $0$"]],
  ["fork", [[1, 0], [0, 1], [2, 1]], [[0, 1], [0, 2]], "the fractions whose denominators are divisible neither by $2$ nor by $3$", ["only $0$", "numerators divisible by $2$", "numerators divisible by $3$"]],
  ["roof", [[0, 0], [2, 0], [1, 1]], [[0, 2], [1, 2]], "the pairs of fractions with odd denominators that are both even or both odd", ["the first is $0$", "the second is $0$", "both are even"]],
  ["tower", [[1, 0], [1, 1], [1, 2]], [[0, 1], [1, 2]], null, ["", "", ""]],
];
export const shapeSays = (i, k) => { const [, , , ring, reds] = SHAPES[i]; return !ring ? "Which ring could have this shape? That will take two more chapters." : k === null ? `This is the shape of ${ring}. Tap a dot.` : `The ring: ${ring}. Red here: ${reds[k]}.`; };

// ---- lines and stations ---- links[line][station] = true or false; stations stand at x = 1, 2, 3
export const pieces3 = (links) => { // number of connected parts of the shape
  const near = (a, b) => (a < 3 && b > 2 ? links[a][b - 3] : a > 2 && b < 3 ? links[b][a - 3] : false), seen = new Set(), used = [0, 1, 2, ...[3, 4, 5].filter((s) => links.some((l) => l[s - 3]))];
  let n = 0; for (const s of used) if (!seen.has(s)) { n++; const todo = [s]; while (todo.length) { const a = todo.pop(); if (seen.has(a)) continue; seen.add(a); for (const b of used) if (near(a, b)) todo.push(b); } } return n;
};
/** An element: for each line a polynomial with the given values at its stations. */
export function element(links, values, wild) { return links.map((l, i) => { const at = [1, 2, 3].filter((_, s) => l[s]); return (x) => at.reduce((sum, a) => sum + values[a - 1] * at.reduce((p, b) => (b === a ? p : (p * (x - b)) / (a - b)), 1), 0) + wild[i] * at.reduce((p, b) => p * (x - b), 1); }); }
export const netSays = (links) => { const s = [0, 1, 2].filter((t) => links.some((l) => l[t])).length, n = pieces3(links); return `$3$ lines and $${s}$ ${s === 1 ? "station" : "stations"}, so $${3 + s}$ colourings. ${n === 1 ? "The ring is in one piece." : `The ring comes apart into $${n}$ rings.`}`; };

// ---- collapse ----
export const left = (x, y, m, b) => y ** m * (1 + b * y);
export const collapseSays = (x, y, m, b) => { const v = left(x, y, m, b), ok = v % x === 0; return `$${y}^${m} \\cdot (1 ${b < 0 ? "-" : "+"} ${Math.abs(b)} \\cdot ${y}) = ${v}$. ${ok ? `It is a multiple of $${x}$, namely $${x} \\cdot ${v / x < 0 ? `(${v / x})` : v / x}$.` : `On division by $${x}$ it leaves $${mod(v, x)}$.`}`; };
/** Small m and b that work, for x, y >= 1. */
export function solve(x, y) { let r = x, m = 0, g; while ((g = gcd(r, y)) > 1) r /= g, m++; for (let b = 0; ; b++) { if ((1 + b * y) % r === 0) return [m, b]; if ((1 - b * y) % r === 0) return [m, -b]; } }

// ---- sequences that are constant in the end ---- bits: the first eight, tail: the value from then on
export const seqSays = (bits, tail) => { const red = bits.map((v, i) => (v ? null : i + 1)).filter(Boolean); return `The sequence is zero at ${red.length ? `$${red.join(", ")}$` : "none of the first eight places"}${tail ? ", and nowhere else." : ", and at all later places. It is red at the end too."}`; };
