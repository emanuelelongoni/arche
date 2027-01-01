/** Laws that a reader types, and small algebras to try them in. */

export type Term = { v: string } | { n: number } | { op: "+" | "-" | "*"; a: Term; b: Term } | { op: "^"; a: Term; k: number };
export type Law = { left: Term; right: Term; letters: string[] };
export type World<T> = { all: readonly T[]; mul: (a: T, b: T) => T; inv: (a: T) => T; num: (n: number) => T; add?: (a: T, b: T) => T; neg?: (a: T) => T; same: (a: T, b: T) => boolean };

/** Reads "x x' x = x". With `ring` the signs + and − and the numbers 0, 1, 2, … are allowed, without it the only constant is the neutral element, e or 1. Numbers and exponents have at most three digits, and two powers may not follow each other. Says in words what it cannot read. */
export function read(text: string, ring: boolean): Law | string {
  const s = text.replace(/\s+/g, " ").replace(/·/g, "*").replace(/−/g, "-").replace(/⁻¹/g, "'").trim();
  const sides = s.split("=");
  if (sides.length !== 2) return "A law has two sides with one = between them.";
  const letters = new Set<string>();
  let at = 0;
  let src = "";
  const skip = () => {
    while (src[at] === " ") at++;
    return src[at];
  };
  const fail = (m: string): never => {
    throw new Error(m);
  };
  const atom = (): Term => {
    const c = skip();
    if (c === "(") {
      at++;
      const t = sum();
      if (skip() !== ")") fail("A bracket is not closed.");
      at++;
      return t;
    }
    if (/[xyz]/.test(c ?? "")) {
      at++;
      letters.add(c);
      return { v: c };
    }
    if (!ring && (c === "e" || c === "1")) {
      at++;
      return { n: 1 };
    }
    if (ring && /\d/.test(c ?? "")) {
      const m = /^\d+/.exec(src.slice(at))![0];
      if (m.length > 3) fail("A number may have at most three digits here.");
      at += m.length;
      return { n: +m };
    }
    return fail(c ? `The sign ${c} is not understood here.` : "Something is missing at the end of a side.");
  };
  const power = (): Term => {
    let t = atom();
    let raised = false;
    for (;;) {
      const c = skip();
      if (c === "'") {
        at++;
        t = { op: "^", a: t, k: -1 };
      } else if (c === "^") {
        if (raised) fail("Two powers follow each other. Write (x^2)^3, or x^8 if you mean x to the power 2^3.");
        raised = true;
        at++;
        skip();
        const m = /^(?:\(\s*(-?\d+)\s*\)|(-?\d+))/.exec(src.slice(at));
        if (!m) return fail(src[at] === "(" ? "After ^( there must be a whole number and a closing bracket." : "After ^ there must be a whole number.");
        if ((m[1] ?? m[2]).replace("-", "").length > 3) fail("An exponent may have at most three digits here.");
        at += m[0].length;
        t = { op: "^", a: t, k: +(m[1] ?? m[2]) };
      } else return t;
    }
  };
  const product = (): Term => {
    if (ring && skip() === "-") {
      at++;
      return { op: "-", a: { n: 0 }, b: product() };
    }
    let t = power();
    for (let c = skip(); c && /[xyz(e\d*]/.test(c); c = skip()) {
      if (c !== "*") t = { op: "*", a: t, b: power() };
      else {
        at++;
        // after a written sign for the product a factor may begin with a minus: x · -1
        if (ring && skip() === "-") {
          at++;
          t = { op: "*", a: t, b: { op: "-", a: { n: 0 }, b: power() } };
        } else t = { op: "*", a: t, b: power() };
      }
    }
    return t;
  };
  const sum = (): Term => {
    let t = product();
    for (let c = skip(); ring && (c === "+" || c === "-"); c = skip()) {
      at++;
      t = { op: c, a: t, b: product() };
    }
    return t;
  };
  const side = (part: string) => {
    src = part;
    at = 0;
    const t = sum();
    if (skip()) fail(`The sign ${src[at]} is not understood here.`);
    return t;
  };
  try {
    const [left, right] = sides.map(side);
    return { left, right, letters: [...letters].sort() };
  } catch (e) {
    return (e as Error).message;
  }
}

export function value<T>(t: Term, w: World<T>, at: Record<string, T>): T {
  if ("v" in t) return at[t.v];
  if ("n" in t) return w.num(t.n);
  const a = value(t.a, w, at);
  if (t.op === "^") {
    const b = t.k < 0 ? w.inv(a) : a;
    let r = w.num(1);
    for (let i = 0; i < Math.abs(t.k); i++) r = w.mul(r, b);
    return r;
  }
  const b = value(t.b, w, at);
  return t.op === "*" ? w.mul(a, b) : w.add!(a, t.op === "-" ? w.neg!(b) : b);
}

/** For how many choices of values both sides agree, of how many, and the first choice for which they do not. */
export function test<T>(law: Law, w: World<T>) {
  let good = 0;
  let of = 0;
  let bad: Record<string, T> | undefined;
  const go = (i: number, at: Record<string, T>) => {
    if (i < law.letters.length) return w.all.forEach((v) => go(i + 1, { ...at, [law.letters[i]]: v }));
    of++;
    if (w.same(value(law.left, w, at), value(law.right, w, at))) good++;
    else bad ??= at;
  };
  go(0, {});
  return { good, of, bad };
}

export const mod = (a: number, n: number) => ((a % n) + n) % n;
const upTo = (n: number) => Array.from({ length: n }, (_, i) => i);

/** The field with p elements, where the inverse of 0 is 0. */
export const field = (p: number): World<number> => ({
  all: upTo(p),
  add: (a, b) => (a + b) % p,
  neg: (a) => mod(-a, p),
  mul: (a, b) => (a * b) % p,
  inv: (a) => upTo(p).find((b) => (a * b) % p === 1) ?? 0,
  num: (n) => mod(n, p),
  same: (a, b) => a === b,
});

export type Pair = readonly [number, number];
export const pairs = (p: number, q: number): World<Pair> => {
  const [A, B] = [field(p), field(q)];
  return {
    all: A.all.flatMap((a) => B.all.map((b): Pair => [a, b])),
    add: (a, b) => [A.add!(a[0], b[0]), B.add!(a[1], b[1])],
    neg: (a) => [A.neg!(a[0]), B.neg!(a[1])],
    mul: (a, b) => [A.mul(a[0], b[0]), B.mul(a[1], b[1])],
    inv: (a) => [A.inv(a[0]), B.inv(a[1])],
    num: (n) => [A.num(n), B.num(n)],
    same: (a, b) => a[0] === b[0] && a[1] === b[1],
  };
};

/** Both groups with eight elements consist of the r^m and r^m s with 0 ≤ m < 4 and s r = r⁻¹ s. In the first s² = 1, in the second s² = r². */
const eight = (square: 0 | 2): World<Pair> => {
  const mul = (a: Pair, b: Pair): Pair => [mod(a[0] + (a[1] ? -b[0] : b[0]) + (a[1] && b[1] ? square : 0), 4), (a[1] + b[1]) % 2];
  const all = upTo(8).map((i): Pair => [i % 4, i >> 2]);
  const same = (a: Pair, b: Pair) => a[0] === b[0] && a[1] === b[1];
  return { all, mul, same, num: () => [0, 0], inv: (a) => all.find((b) => same(mul(a, b), [0, 0]))! };
};
export const square = eight(0);
export const quaternions = eight(2);
export const nameSquare = ([m, s]: Pair) => (s ? `${["", "r", "r²", "r³"][m]}s` : ["e", "r", "r²", "r³"][m]);
/** Here r is i and s is j, so r s is k. */
export const nameQuaternion = ([m, s]: Pair) => (s ? ["j", "k", "−j", "−k"][m] : ["1", "i", "−1", "−i"][m]);

// ---- rows of three places with entries 0 and 1, written as numbers from 0 to 7

export const vote = (a: number, b: number, c: number) => (a & b) | (b & c) | (c & a);
export const odd = (a: number, b: number, c: number) => a ^ b ^ c;
/** Three rows of the set for which the rule leads out of it. */
export function leads(set: readonly number[], rule: (a: number, b: number, c: number) => number) {
  for (const a of set) for (const b of set) for (const c of set) if (!set.includes(rule(a, b, c))) return [a, b, c];
}
export const closeUnder = (set: readonly number[], rule: (a: number, b: number, c: number) => number): number[] => {
  const out = leads(set, rule);
  return out ? closeUnder([...set, rule(out[0], out[1], out[2])], rule) : [...set].sort();
};
/** The rows that agree at any two places with a row of the set. */
export const fromShadows = (set: readonly number[]) => upTo(8).filter((r) => [3, 5, 6].every((two) => set.some((s) => (s & two) === (r & two))));

// ---- sets of pairs

export const closePairs = (start: readonly Pair[], rule: (a: Pair, b: Pair, c: Pair) => Pair[]): Pair[] => {
  const seen = new Map(start.map((p) => [String(p), p]));
  for (let size = -1; size !== seen.size; ) {
    size = seen.size;
    const now = [...seen.values()];
    for (const a of now) for (const b of now) for (const c of now) for (const d of rule(a, b, c)) seen.set(String(d), d);
  }
  return [...seen.values()];
};
/** Three pairs of the set whose fourth corner is missing, and this corner. */
export function missing(set: readonly Pair[]) {
  const has = new Set(set.map(String));
  for (const [a, c] of set) for (const [b, c2] of set) if (c === c2) for (const [b2, d] of set) if (b === b2 && !has.has(`${a},${d}`)) return { corners: [[a, c], [b, c], [b, d]] as Pair[], fourth: [a, d] as Pair };
}

// ---- a machine with three states: machine[letter][state] is the next state

export type Machine = readonly (readonly number[])[];
/** What the words do with the states. Each entry has a shortest word that does it. */
export function monoid(m: Machine) {
  const all = new Map([["0,1,2", { does: [0, 1, 2], word: "" }]]);
  for (const e of all.values())
    m.forEach((next, l) => {
      const does = e.does.map((s) => next[s]);
      if (!all.has(String(does))) all.set(String(does), { does, word: e.word + "ab"[l] });
    });
  return [...all.values()];
}
/** The powers t, t², … of a map of the states: how many come before the cycle, and how long the cycle is. */
export function powers(t: readonly number[]) {
  const seen: string[] = [];
  for (let now = [...t]; ; now = now.map((s) => t[s])) {
    const at = seen.indexOf(String(now));
    if (at >= 0) return { before: at, cycle: seen.length - at };
    seen.push(String(now));
  }
}
