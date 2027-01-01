// The mathematics of the pieces, without a page.

// ---- heaps of cards ----
export const sorted = (h) => h.filter((x) => x > 0).sort((a, b) => b - a);
/** One card from every heap, and a new heap of them. */
export const move = (h) => sorted([h.length, ...h.map((x) => x - 1)]);
export const partitions = (n, most = n) => {
  if (!n) return [[]];
  const out = [];
  for (let a = Math.min(n, most); a; a--) for (const r of partitions(n - a, a)) out.push([a, ...r]);
  return out;
};
/** The way from a position until it repeats: the places, and where the ring begins. */
export const future = (h) => {
  const way = [], seen = new Map();
  for (let p = sorted(h); ; p = move(p)) {
    const k = p.join();
    if (seen.has(k)) return { way, tail: seen.get(k), ring: way.length - seen.get(k) };
    seen.set(k, way.length), way.push(p);
  }
};
const list = (h) => `$${h.join(", ")}$`;
const moves = (n) => (n === 1 ? "one move" : `$${n}$ moves`);
/** `way` holds all positions since the beginning. */
export const heapWords = (way) => {
  const now = way.at(-1), n = way.length - 1;
  if (!n) return `The heaps have ${list(now)} cards.`;
  const first = way.findIndex((h) => h.join() === now.join());
  if (first === n) return `After ${moves(n)}: ${list(now)}.`;
  if (move(now).join() === now.join()) return `After ${moves(n)}: ${list(now)}. The move changes nothing any more.`;
  return `After ${moves(n)}: ${list(now)}. This was there before, after ${first ? moves(first) : "no move at all"}. From now on it goes round.`;
};
/** All positions of n cards as a drawing: x from 0 to `width`, depth 0 for the rings. */
export const mapOf = (n) => {
  const all = partitions(n), key = (h) => h.join(), of = new Map(all.map((h) => [key(h), { h, from: [], ring: false, depth: 0 }]));
  for (const p of of.values()) (p.next = of.get(key(move(p.h)))), p.next.from.push(p);
  const rings = [];
  for (const p of of.values()) {
    const f = future(p.h);
    p.depth = f.tail;
    if (!f.tail && !p.ring) {
      const r = f.way.map((h) => of.get(key(h)));
      r.forEach((q) => (q.ring = true)), rings.push(r);
    }
  }
  let x = 0;
  const lay = (p) => {
    const kids = p.from.filter((q) => !q.ring);
    if (!kids.length) p.x = x++;
    else kids.forEach(lay), (p.x = (kids[0].x + kids.at(-1).x) / 2);
  };
  rings.forEach((r) => r.forEach(lay));
  return { points: [...of.values()], rings, width: x - 1, depth: Math.max(...[...of.values()].map((p) => p.depth)) };
};
export const mapWords = (h) => {
  const f = future(h), back = canBefore(h);
  const end = f.ring === 1 ? "rests" : `goes round in a ring of $${f.ring}$`;
  return `${list(h)}. ${f.tail ? `After ${moves(f.tail)} it ${end}.` : f.ring === 1 ? "This position rests." : `This position lies on a ring of $${f.ring}$.`} ${back ? "" : "No move leads here."}`.trim();
};
/** Is there a position from which one gets to h? The heaps, none of them empty, may stand in any order. */
export const canBefore = (h) => !h.length || Math.max(...h) >= h.length - 1;

// ---- the slanted board: a card is [i, j], the j-th from below in the i-th heap ----
export const cardsOf = (h) => h.flatMap((s, i) => Array.from({ length: s }, (_, j) => [i + 1, j + 1]));
export const turn = (cards) => cards.map(([i, j]) => (j > 1 ? [i + 1, j - 1] : [1, i]));
/** Slide the cards of each row together. This gives the same heaps as sorting them, and follows single cards. */
export const fall = (cards) => cards.map(([i, j]) => [cards.filter(([a, b]) => b === j && a <= i).length, j]);
export const levels = (cards) => cards.reduce((s, [i, j]) => s + i + j - 1, 0);
export const heapsOf = (cards) => {
  const h = [];
  for (const [i] of cards) h[i - 1] = (h[i - 1] ?? 0) + 1;
  return Array.from(h, (x) => x ?? 0);
};
export const boardWords = (cards, turned, before) => {
  const s = levels(cards), h = heapsOf(cards);
  if (turned && levels(fall(cards)) < s) return `The move is made. The heaps are ${list(h)} now, and they are not in order. The sum of the levels is still $${s}$.`;
  if (turned) return `The move is made: ${list(h)}. The heaps are in order, and nothing falls. The sum of the levels stays $${s}$.`;
  if (before > s) return `The heaps are in order: ${list(h)}, and boxes have fallen. The sum of the levels was $${before}$ and is $${s}$ now.`;
  return `The heaps are ${list(h)}. The sum of the levels is $${s}$.`;
};

// ---- the dough, in fractions [p, q] ----
export const gcd = (a, b) => (b ? gcd(b, a % b) : a);
export const frac = ([p, q]) => {
  const g = gcd(p, q) || 1;
  return q / g === 1 ? `$${p / g}$` : `$\\frac{${p / g}}{${q / g}}$`;
};
export const fold = ([p, q]) => [2 * p <= q ? 2 * p : 2 * q - 2 * p, q];
export const letter = ([p, q]) => (2 * p <= q ? "L" : "R");
export const doughWords = (way) => {
  const now = way.at(-1), n = way.length - 1, first = way.findIndex(([p, q]) => BigInt(p) * BigInt(now[1]) === BigInt(now[0]) * BigInt(q)), folds = (k) => (k === 1 ? "one fold" : `$${k}$ folds`);
  const place = `${n ? `After ${folds(n)} the` : "The"} raisin is at ${frac(now)}.`;
  if (first === n) return place;
  if (n - first === 1 || fold(now)[0] === now[0]) return `${place} It rests.`;
  return `${place} It was there ${n - first === 1 ? "one fold" : folds(n - first)} ago, so it goes round.`;
};
/** The piece of dough whose raisins may begin their diary with `word`: its left end over 2^n, and whether it is turned round after n folds. For at most 52 letters, so that all numbers are exact. */
export const pieceOf = (word) => {
  if (word.length > 52) throw new RangeError("more than 52 letters");
  let left = 0, turned = false;
  for (const c of word) (left = 2 * left + ((c === "R") !== turned ? 1 : 0)), (turned = turned !== (c === "R"));
  return { left, parts: 2 ** word.length, turned };
};
/** The raisin whose diary repeats `word`, of 1 to 52 letters, for ever. */
export const ringPlace = (word) => {
  if (!word) throw new RangeError("no letter");
  // T^n on the piece is parts * x - left, or left + 1 - parts * x
  const { left, parts, turned } = pieceOf(word);
  return turned ? [left + 1, parts + 1] : [left, parts - 1];
};
export const diaryWords = (word) => {
  if (!word) return "No letter yet. The raisin can be anywhere.";
  const { left, parts } = pieceOf(word), many = word.length > 1;
  return `The raisin is between ${frac([left, parts])} and ${frac([left + 1, parts])}. If ${many ? "these letters are" : "this letter is"} repeated for ever, it is at ${frac(ringPlace(word))}.`;
};

// ---- a pushed raisin and its shadow ----
export const T = (x) => (x <= 0.5 ? 2 * x : 2 * (1 - x));
/** Fold and push, without any rounding: the places and the pushes are whole numbers of hundredths. */
export const pushed = (y, by) => Math.min(100, Math.max(0, Math.min(2 * y, 200 - 2 * y) + by));
/** The honest raisin that ends where the pushed one is, and that was always in the same half. A place [a, q] means a/q hundredths, exactly. */
export const shadow = (ys) => {
  const xs = [[BigInt(ys.at(-1)), 1n]];
  for (let i = ys.length - 2; i >= 0; i--) {
    const [a, q] = xs[0];
    xs.unshift([ys[i] <= 50 ? a : 200n * q - a, 2n * q]);
  }
  return xs;
};
/** The greatest distance of the two, in thousandths of the strip, rounded up. */
export const gap = (ys, xs) =>
  Math.max(...ys.map((y, i) => {
    const [a, q] = xs[i], d = BigInt(y) * q - a;
    return Number((10n * (d < 0n ? -d : d) + q - 1n) / q);
  }));
export const pushWords = (ys, e) => {
  const n = ys.length - 1;
  const push = `A push moves the raisin by $${e / 100}$, or less if it comes to an end of the strip.`;
  if (!n) return `${push} Fold, and push.`;
  const g = gap(ys, shadow(ys));
  return `$${n}$ ${n === 1 ? "fold" : "folds"}. ${g ? `The honest raisin was never farther away than $${(g / 1000).toFixed(3)}$.` : "At the beginning and after every fold the two raisins were at the same place."} ${push}`;
};

// ---- lists of fractions ----
export const lists = {
  add: { name: "one fraction", of: [[3, 2]] },
  least: { name: "three fractions", of: [[5, 6], [1, 2], [1, 3]] },
  times: { name: "six fractions", of: [[455, 33], [11, 13], [1, 11], [3, 7], [11, 2], [1, 3]] },
  primes: { name: "Conway's fourteen", of: [[17, 91], [78, 85], [19, 51], [23, 38], [29, 33], [77, 29], [95, 23], [77, 19], [1, 17], [11, 13], [13, 11], [15, 2], [1, 7], [55, 1]] },
};
/** The next number and the place of the fraction that was used, or null at the end. The fractions are positive. */
export const next = (of, n) => {
  const i = of.findIndex(([p, q]) => (n * BigInt(p)) % BigInt(q) === 0n);
  return i < 0 ? null : { n: (n * BigInt(of[i][0])) / BigInt(of[i][1]), i };
};
/** The prime factors of a positive whole number that has none above 29, as in all lists here. */
export const factors = (n) => {
  const out = [];
  for (const p of [2n, 3n, 5n, 7n, 11n, 13n, 17n, 19n, 23n, 29n]) {
    let e = 0;
    while (n % p === 0n) (n /= p), e++;
    if (e) out.push([Number(p), e]);
  }
  if (n !== 1n) throw new RangeError("a prime factor above 29");
  return out;
};
export const product = (n) => (n === 1n ? "$1$" : `$${factors(n).map(([p, e]) => (e === 1 ? p : `${p}^{${e}}`)).join(" \\cdot ")}$`);
/** For a positive whole number: the exponent if it is a power of 2, or 0. */
export const powerOf2 = (n) => (n & (n - 1n) ? 0 : n.toString(2).length - 1);
export const listWords = (steps, stopped, found) => {
  const s = steps === 1 ? "one step" : `$${steps}$ steps`;
  if (stopped) return steps ? `No fraction will do. The run has stopped after ${s}.` : "No fraction will do for the number at the beginning. The run has stopped without a step.";
  if (found?.length) return `${steps ? `After ${s}.` : ""} After the first number the powers of $2$ so far have the exponents $${found.join(", ")}$.`;
  return steps ? `After ${s}. The fraction that was used is marked.` : "Take a step: the first fraction that gives a whole number is used.";
};
