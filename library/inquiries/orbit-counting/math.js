// What the pieces calculate. Nothing here touches the page.
const upto = (n) => Array.from({ length: n }, (_, i) => i);
export const factorial = (n) => upto(n).reduce((a, i) => a * (i + 1), 1);
export const permutations = (n) => (n ? permutations(n - 1).flatMap((p) => upto(n).map((i) => [...p.slice(0, i), n - 1, ...p.slice(i)])) : [[]]);

/** The cycles of a move, given as the list of its goals. */
export const cycles = (g) => {
  const seen = new Set(), out = [];
  g.forEach((_, i) => {
    if (seen.has(i)) return;
    const c = [];
    for (let j = i; !seen.has(j); j = g[j]) seen.add(j), c.push(j);
    out.push(c);
  });
  return out;
};
export const isOdd = (g) => (g.length - cycles(g).length) % 2 === 1;
/** All moves that a few moves generate. */
export const closure = (gens) => {
  const list = [gens[0].map((_, i) => i)], seen = new Set([list[0].join()]);
  for (const g of list) for (const h of gens) {
    const k = g.map((x) => h[x]);
    if (!seen.has(k.join())) seen.add(k.join()), list.push(k);
  }
  return list;
};

// the squares with four digits, written as 16 numbers from 0 to 3
export const fits = (s) => {
  const lines = upto(4).flatMap((i) => [upto(4).map((j) => 4 * i + j), upto(4).map((j) => 4 * j + i), upto(4).map((j) => 4 * (2 * (i >> 1) + (j >> 1)) + 2 * (i & 1) + (j & 1))]);
  return lines.every((l) => new Set(l.map((k) => s[k])).size === 4);
};
export const squares = () => {
  const out = [], s = Array(16).fill(-1);
  const free = (k, v) => upto(k).every((j) => s[j] !== v || (j >> 2 !== k >> 2 && (j & 3) !== (k & 3) && (j >> 3 !== k >> 3 || (j & 3) >> 1 !== (k & 3) >> 1)));
  const go = (k) => {
    if (k === 16) return out.push([...s]);
    for (let v = 0; v < 4; v++) if (free(k, v)) (s[k] = v), go(k + 1), (s[k] = -1);
  };
  go(0);
  return out;
};
export const swapRows = (s, a, b) => upto(16).map((k) => s[4 * (k >> 2 === a ? b : k >> 2 === b ? a : k >> 2) + (k & 3)]);
export const swapHalves = (s) => upto(16).map((k) => s[(k + 8) % 16]);
export const turnOver = (s) => upto(16).map((k) => s[4 * (k & 3) + (k >> 2)]);
export const rename = (s, a, b) => s.map((v) => (v === a ? b : v === b ? a : v));
/** For each of the four blocks the pairing on its diagonals: the partner of the digit 1. */
export const diagonals = (s) => [0, 2, 8, 10].map((o) => {
  const [a, b, c, d] = [s[o], s[o + 1], s[o + 4], s[o + 5]];
  return a === 0 ? d : d === 0 ? a : b === 0 ? c : b;
});

// the cube: the corner number i has the coordinates i & 1, i >> 1 & 1, i >> 2 & 1
const signed = permutations(3).flatMap((p) => upto(8).map((s) => ({ p, s })));
const turnsRight = ({ p, s }) => {
  const swaps = 3 - cycles(p).length, minus = upto(3).filter((i) => (s >> i) & 1).length;
  return (swaps + minus) % 2 === 0;
};
const onCorners = ({ p, s }) => upto(8).map((c) => upto(3).reduce((a, i) => a | ((((c >> p[i]) ^ (s >> i)) & 1) << i), 0));
const onFaces = ({ p, s }) => upto(6).map((f) => {
  const i = p.indexOf(f >> 1);
  return 2 * i + ((f & 1) ^ ((s >> i) & 1));
});
export const TURNS = signed.filter(turnsRight).map(onCorners);
export const WITH_MIRRORS = signed.map(onCorners);
export const FACE_TURNS = signed.filter(turnsRight).map(onFaces);
const carry = (g, x) => g.reduce((y, to, from) => y | (((x >> from) & 1) << to), 0);
/** All patterns of the same kind; x is a number from 0 to 255. */
export const kindOf = (x, how) => {
  const moved = (how === "mirror" ? WITH_MIRRORS : TURNS).map((g) => carry(g, x));
  return [...new Set(how === "exchange" ? [...moved, ...moved.map((y) => 255 ^ y)] : moved)].sort((a, b) => a - b);
};
export const KINDS = { turns: 23, exchange: 15, mirror: 22 };

/** The lines on a face with the corners 0, 1, 2, 3 in a circle; the side number i joins i and i + 1. */
export const faceLines = (inside, rule) => {
  const cut = upto(4).filter((i) => inside[i] !== inside[(i + 1) % 4]);
  if (cut.length < 4) return cut.length ? [cut] : [];
  return upto(4).filter((i) => inside[i] === (rule === "inside")).map((i) => [(i + 3) % 4, i].sort());
};

// nets
const gcd = (a, b) => (b ? gcd(b, a % b) : a);
const sums = function* (n, top = n) {
  if (!n) yield [];
  for (let k = Math.min(n, top); k; k--) for (const r of sums(n - k, k)) yield [k, ...r];
};
const big = (n) => upto(n).reduce((a, i) => a * BigInt(i + 1), 1n);
export const pairCycles = (type) => type.reduce((a, l, i) => a + Math.floor(l / 2) + type.slice(0, i).reduce((b, m) => b + gcd(l, m), 0), 0);
/** The number of kinds of nets with n points. */
export const nets = (n) => {
  const all = big(n);
  let total = 0n;
  for (const type of sums(n)) {
    let same = 1n;
    for (const l of new Set(type)) {
      const m = type.filter((x) => x === l).length;
      same *= BigInt(l) ** BigInt(m) * big(m);
    }
    total += (all / same) << BigInt(pairCycles(type));
  }
  return total / all;
};
/** How often the plain quotient goes into the number of kinds. */
export const mistake = (n, kinds) => Number((kinds * big(n) * 1000000n) >> BigInt((n * (n - 1)) / 2)) / 1e6;
export const plain = (n) => 2 ** ((n * (n - 1)) / 2) / factorial(n);

// the walk
export const shuffle = (list, chance) => {
  const a = [...list];
  for (let i = a.length - 1; i > 0; i--) {
    const j = Math.floor(chance() * (i + 1));
    [a[i], a[j]] = [a[j], a[i]];
  }
  return a;
};
/** One round for a row of coins: a move that leaves the row alone, then a row that the move leaves alone. */
export const round = (x, chance) => {
  const move = x.map((_, i) => i);
  for (const side of [0, 1]) {
    const at = move.filter((i) => x[i] === side), to = shuffle(at, chance);
    at.forEach((i, k) => (move[i] = to[k]));
  }
  // two steps, so that the places are read before they are changed
  const next = [...x], c = cycles(move);
  for (const cycle of c) {
    const v = chance() < 0.5 ? 0 : 1;
    for (const i of cycle) next[i] = v;
  }
  return { move, cycles: c, x: next };
};

// colourings of a few places
const ring = (n) => closure([upto(n).map((i) => (i + 1) % n)]);
export const FIGURES = {
  domino: { name: "A domino", n: 2, moves: permutations(2) },
  three: { name: "A ring of three", n: 3, moves: ring(3) },
  four: { name: "A ring of four", n: 4, moves: ring(4) },
  bag: { name: "A bag of three", n: 3, moves: permutations(3) },
};
export const colourings = ({ n, moves }, k) => {
  const seen = new Set(), out = [];
  for (let code = 0; code < k ** n; code++) {
    const x = upto(n).map((i) => Math.floor(code / k ** i) % k);
    if (seen.has(x.join())) continue;
    let odd = false;
    for (const g of moves) {
      const y = g.map((j) => x[j]);
      seen.add(y.join());
      if (isOdd(g) && y.join() === x.join()) odd = true;
    }
    out.push({ x, odd });
  }
  return out;
};
export const polynomial = ({ moves }, k) => moves.reduce((a, g) => a + k ** cycles(g).length, 0) / moves.length;

// groups with one kind of places
const line = (p) => upto(p).flatMap((b) => upto(p - 1).map((a) => upto(p).map((x) => ((a + 1) * x + b) % p)));
export const GROUPS = {
  clock: { name: "A clock with six hours", n: 6, moves: ring(6) },
  square: { name: "Corners of a square", n: 4, moves: closure([[1, 2, 3, 0], [0, 3, 2, 1]]) },
  all: { name: "All moves of four", n: 4, moves: permutations(4) },
  line: { name: "$ax + b$ modulo $5$", n: 5, moves: line(5) },
  faces: { name: "Faces of a cube", n: 6, moves: FACE_TURNS },
  corners: { name: "Corners of a cube", n: 8, moves: TURNS },
};
export const rests = (g) => g.filter((x, i) => x === i).length;
export const kindsOfPairs = ({ n, moves }) => {
  const seen = new Set();
  let count = 0;
  for (let p = 0; p < n; p++) for (let q = 0; q < n; q++) if (!seen.has(`${p},${q}`)) {
    count++;
    for (const g of moves) seen.add(`${g[p]},${g[q]}`);
  }
  return count;
};
