// The mathematics of the pieces, without a page.

// ---- the square of digits
export const change = { "2x+3": (x) => (2 * x + 3) % 10, "9-x": (x) => 9 - x, "x+1": (x) => (x + 1) % 10, "3x+4": (x) => (3 * x + 4) % 10 };
export const changed = (table, j) => table.map((row, i) => j(row[i]));
export const agrees = (table, row) => table.findIndex((r) => r.every((x, i) => x === row[i]));

// ---- endless rows of 0 and 1: a list is a function (row, place) from 0, 1, 2, …
export function* fractions() {
  const gcd = (a, b) => (b ? gcd(b, a % b) : a);
  for (let q = 2; ; q++) for (let p = 1; p < q; p++) if (gcd(p, q) === 1) yield [p, q];
}
const first = [];
const all = fractions();
const fraction = (n) => {
  while (first.length <= n) first.push(all.next().value);
  return first[n];
};
/** A coin that always falls in the same way at the same place. */
const coin = (a, b) => {
  let h = Math.imul(a + 1, 374761393) ^ Math.imul(b + 7, 668265263);
  h = Math.imul(h ^ (h >>> 13), 1274126177);
  return ((h ^ (h >>> 16)) >>> 3) & 1;
};
/** The digit of p/q in base two at the place k, where k = 0 is the first after the point. */
const binary = ([p, q], k) => {
  let r = p;
  for (let i = 0; i < k; i++) r = (2 * r) % q;
  return 2 * r >= q ? 1 : 0;
};
export const lists = {
  fractions: (i, k) => binary(fraction(i), k),
  multiples: (i, k) => ((k + 1) % (i + 1) ? 0 : 1),
  coins: coin,
};
export const missing = (list) => (k) => 1 - list(k, k);
/** The list with a row put on top. */
export const onTop = (row, list) => (i, k) => (i ? list(i - 1, k) : row(k));

// ---- eight programs. Each is a walk: it yields nothing while it works and returns its answer.
const prime = function* (m) {
  if (m < 2) return false;
  for (let d = 2; d * d <= m; d++) {
    yield;
    if (m % d === 0) return false;
  }
  return true;
};
export const programs = [
  { says: "Add $n$ to itself $n$ times.", now: () => "", *run(n) { let s = 0; for (let i = 0; i < n; i++) (yield, (s += n)); return s; } },
  { says: "Go down from $n$ in steps of $2$ until you meet $0$. Answer with the number of steps.", now: () => "It has passed by $0$ and is far below it.", never: (n) => n % 2 === 1, *run(n) { let k = 0; for (let x = n; x !== 0; x -= 2, k++) yield; return k; } },
  { says: "Halve the number if it is even, and otherwise take three times the number plus $1$, until you meet $1$. Answer with the number of steps.", now: () => "It has $0$ before it, and takes half of it.", never: (n) => n === 0, *run(n) { let k = 0; for (let x = n; x !== 1; x = x % 2 ? 3 * x + 1 : x / 2, k++) yield; return k; } },
  { says: "Find the first prime number above $n$.", now: () => "", *run(n) { for (let m = n + 1; ; m++) { yield; if (yield* prime(m)) return m; } } },
  { says: "Find a number whose square is $n$.", now: () => "It tries larger and larger numbers.", never: (n) => ![0, 1, 4].includes(n), *run(n) { for (let x = 0; ; x++) { yield; if (x * x === n) return x; } } },
  { says: "Find the first number $x$ above $0$ for which $n \\cdot x^2 + 1$ is a square.", now: () => "It tries larger and larger $x$.", never: (n) => n === 1 || n === 4, *run(n) { for (let x = 1; ; x++) { yield; if (Number.isInteger(Math.sqrt(n * x * x + 1))) return x; } } },
  { says: "Find an odd number above $n$ that is the sum of its smaller divisors.", now: () => "It has not found one, and neither has anybody else.", unknown: true, *run(n) { for (let m = n + 1 + (n % 2); ; m += 2) { let s = 0; for (let d = 1; d <= m / 3; d += 2) { yield; if (m % d === 0) s += d; } if (s === m && m > 1) return m; } } },
  { says: "Find the first number whose walk to $1$, by the rule of program $2$, has more than $20n$ steps.", now: () => "", *run(n) { for (let m = 1; ; m++) { let k = 0; for (let x = m; x !== 1; x = x % 2 ? 3 * x + 1 : x / 2, k++) yield; if (k > 20 * n) return m; } } },
];
/** The answer and the number of steps, or nothing if there is no answer within the limit. */
export function run(e, n, limit) {
  const walk = programs[e].run(n);
  for (let t = 1; t <= limit; t++) {
    const { done, value } = walk.next();
    if (done) return { answer: value, steps: t };
  }
  return null;
}

// ---- the machine with quotation marks
export const quote = (t) => `“${t}”`;
const plain = (t) => t.replace(/[„“”"«»]/g, '"');
/** Curly marks for the eye: a mark after a space or at the beginning opens, any other closes. */
export const curly = (t) => plain(t).replace(/(^|\s|“)"/g, "$1“").replace(/"/g, "”");
export const commands = {
  twice: (t) => `${t} "${t}"`,
  loud: (t) => t.toUpperCase(),
  backwards: (t) => [...t].reverse().join(""),
  count: (t) => String([...t].length),
};
export function read(text) {
  const t = plain(text).trim(), a = t.indexOf('"'), b = t.lastIndexOf('"');
  if (a < 0 || a === b || b !== t.length - 1) return { wrong: "The program must end with a text in quotation marks." };
  const words = t.slice(0, a).split(/\s+/).filter(Boolean), odd = words.find((w) => !commands[w]);
  if (odd) return { wrong: `The machine does not know the command ${odd}.` };
  return { program: `${words.map((w) => `${w} `).join("")}"${t.slice(a + 1, b)}"`, words, text: t.slice(a + 1, b) };
}
export function print(text) {
  const r = read(text);
  return r.wrong ? r : { ...r, out: r.words.reduceRight((t, w) => commands[w](t), r.text) };
}
export const aims = [
  ["itself", (p) => p],
  ["itself in capitals", commands.loud],
  ["itself backwards", commands.backwards],
  ["the number of its signs", commands.count],
];

// ---- the printer
export const sentences = ['printed "hello"', 'unprinted "hello"', 'printed "unprinted "hello""', 'unprinted "printed "hello""', 'printed twice "printed twice"', 'unprinted twice "unprinted twice"', 'printed "unprinted twice "unprinted twice""', 'unprinted "unprinted twice "unprinted twice""'];
/** What a sentence speaks about, and whether it says "printed". */
export function about(s) {
  const a = s.indexOf('"'), [word, more] = s.slice(0, a).trim().split(" "), text = s.slice(a + 1, -1);
  return { says: word === "printed", text: more ? commands.twice(text) : text };
}
export const isTrue = (s, printed) => about(s).says === printed.has(about(s).text);

// ---- two players who know each other's text
// A sentence is a function of levels. At the level 0 everything counts as proved. At the level n the sentence
// "A has a proof" holds if A holds at all smaller levels. For a theory that proves nothing false, the value
// at all large levels is the truth (the logic of provability, Solovay).
export const players = {
  Kind: () => true,
  Hard: () => false,
  Fair: (other) => other.every(Boolean),
  Lenient: (other) => !other.every((x) => !x),
};
/** Whether each cooperates, level by level. */
export function meet(a, b, levels = 6) {
  const x = [], y = [];
  for (let n = 0; n < levels; n++) {
    const p = players[a](y), q = players[b](x);
    x.push(p);
    y.push(q);
  }
  return [x, y];
}

// ---- machines with a tape
/** A table is written like 1RB1LC_…: for each state what to do with 0 and with 1; the state Z stops. */
export const parseMachine = (s) => s.split("_").map((r) => [r.slice(0, 3), r.slice(3, 6)].map((c) => ({ write: +c[0], move: c[1] === "R" ? 1 : -1, next: c[2] === "Z" ? -1 : c.charCodeAt(2) - 65 })));
/** Runs a machine. `see` is called with the tape before each step. */
export function work(machine, limit, see) {
  const half = Math.min(limit, 200000) + 2, tape = new Uint8Array(2 * half + 1);
  let at = half, state = 0, steps = 0, low = half, high = half;
  while (state >= 0 && steps < limit && at > 0 && at < 2 * half) {
    see?.(tape, at, state, steps, low, high);
    const c = machine[state][tape[at]];
    tape[at] = c.write;
    at += c.move;
    low = Math.min(low, at);
    high = Math.max(high, at);
    state = c.next;
    steps++;
  }
  see?.(tape, at, state, steps, low, high);
  let ones = 0;
  for (let i = low; i <= high; i++) ones += tape[i];
  return { steps, stopped: state < 0, ones, low, high, middle: half };
}
export const known = { 2: "1RB1LB_1LA1RZ", 3: "1RB1RZ_1LB0RC_1LC1LA", 4: "1RB1LB_1LA0LC_1RZ1LD_1RD0RA", 5: "1RB1LC_1RC1RB_1RD0LE_1LA1LD_1RZ0LA", 6: "1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_1RZ0RA" };
