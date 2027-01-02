// What the pieces calculate. No drawing here, so that check.mjs can test it.
export const left = (x, m) => ((x % m) + m) % m;
const upto = (n) => Array.from({ length: n }, (_, i) => i);

// clerks
export const digitSum = (digits) => digits.reduce((s, d) => s + d, 0);
export const toOne = (n) => (n ? left(n - 1, 9) + 1 : 0); // the digits added again and again
export const alternating = (n) => [...String(n)].reverse().reduce((s, d, i) => s + (i % 2 ? -d : +d), 0);
/** Which checks notice that `wrong` stands in the place of `right`? */
export const noticed = (right, wrong) => ({ nine: left(right - wrong, 9) !== 0, eleven: left(right - wrong, 11) !== 0 });

// coins: the numbers of all heads, added without carrying
export const heard = (board) => board.reduce((s, heads, i) => (heads ? s ^ i : s), 0);

// a machine with faults on a clock with N hours
export const machine = (N, c, faults) => upto(N).map((x) => left(c * x + (faults.get(x) ?? 0), N));
export const detour = (f, x, r) => left(f[(x + r) % f.length] - f[r], f.length);
export const elected = (votes) => {
  const count = new Map();
  for (const v of votes) count.set(v, (count.get(v) ?? 0) + 1);
  return [...count].sort((a, b) => b[1] - a[1])[0];
};

/** What the votes say: the value in front, or none if two values are equally frequent at the top. */
export const standing = (votes) => {
  const list = [...votes], [value, count] = elected(list);
  const top = new Set(list.filter((v) => list.filter((w) => w === v).length === count));
  return { value: top.size > 1 ? null : value, count, total: list.length, majority: 2 * count > list.length };
};

// maps from a clock with nine hours to one with three
export const fails = (f, x, y) => (f[x] + f[y]) % 3 !== f[(x + y) % 9];
export const failures = (f) => upto(81).filter((i) => fails(f, Math.floor(i / 9), i % 9)).length;
export const nearest = (f) => {
  const off = [0, 1, 2].map((c) => f.filter((v, x) => v !== (c * x) % 3).length);
  const d = Math.min(...off);
    return { d, all: [0, 1, 2].filter((c) => off[c] === d) };
};
export const ROUND = upto(9).map((x) => Math.round(x / 3) % 3);

// moves: p[i] is the place to which the card on the place i goes; after(p, q) is "first q, then p"
export const after = (p, q) => q.map((i) => p[i]);
export const back = (p) => p.reduce((q, j, i) => ((q[j] = i), q), []);
export const still = (n) => upto(n);
export const swap = (n, a, b) => upto(n).map((i) => (i === a ? b : i === b ? a : i));
export const round = (n, c) => upto(n).map((i) => (c.includes(i) ? c[(c.indexOf(i) + 1) % c.length] : i));
export const even = (p) => p.reduce((s, x, i) => s + p.slice(i + 1).filter((y) => y < x).length, 0) % 2 === 0;
export const commutator = (a, b) => after(after(a, b), after(back(a), back(b)));
export const all = (n) => (n ? all(n - 1).flatMap((p) => upto(n).map((i) => [...p.slice(0, i), n - 1, ...p.slice(i)])) : [[]]);
export const looks = (k, group) => [...new Set(group.map((g) => after(after(g, k), back(g)).join("")))];
/** All products of the given moves, written as words of digits. */
export const products = (words, n) => {
  const gens = words.map((w) => [...w].map(Number)), seen = new Set([still(n).join("")]), list = [still(n)];
  for (const p of list) for (const g of gens) {
    const q = after(g, p), w = q.join("");
    if (!seen.has(w)) seen.add(w), list.push(q);
  }
  return seen;
};
export const cycles = (p) => {
  const seen = new Set(), out = [];
  p.forEach((_, i) => {
    const c = [];
    for (let j = i; !seen.has(j); j = p[j]) seen.add(j), c.push(j);
    if (c.length > 1) out.push(c);
  });
  return out;
};
export const written = (p, from = 1) => cycles(p).map((c) => `(${c.map((i) => i + from).join("\\,")})`).join("") || "1";
/** The four visits of the messenger, in the order in which they are made. */
export const visits = (a, b, x, y) => [y ? back(b) : still(5), x ? back(a) : still(5), y ? b : still(5), x ? a : still(5)];

// words: letters a, b and their opposites A, B; the last letter acts first
export const opposite = (l) => (l === l.toLowerCase() ? l.toUpperCase() : l.toLowerCase());
export const inFront = (word, l) => (word[0] === opposite(l) ? word.slice(1) : l + word);
/** Where the letter a or b carries which point, as far as the word demands it. */
export const demands = (word, letter) => {
  const go = {}, n = word.length;
  for (let i = 1; i <= n; i++) {
    const l = word[n - i];
    if (l === letter) go[i - 1] = i;
    if (l === opposite(letter)) go[i] = i - 1;
  }
  return go;
};
export const complete = (go, size) => {
  const free = upto(size).filter((j) => !Object.values(go).includes(j));
  return upto(size).map((i) => go[i] ?? free.shift());
};
export const run = (word, a, b, start) => [...word].reverse().reduce((i, l) => ({ a, b, A: back(a), B: back(b) })[l][i], start);
