// What the pieces calculate. No drawing here, so that check.mjs can test it.
export const left = (x, m) => ((x % m) + m) % m;
const upto = (n) => Array.from({ length: n }, (_, i) => i);

// shares in tenths of a per cent, rounded to whole per cents
export const rounded = (tenths) => Math.floor((tenths + 5) / 10);

// groups of moves, written as words of digits; after(p, q) is "first q, then p"
export const after = (p, q) => [...q].map((i) => p[i]).join("");
export const back = (p) => [...p].reduce((r, j, i) => ((r[j] = i), r), []).join("");
export const generated = (gens) => {
  const one = [...gens[0]].map((_, i) => i).join(""), list = [one];
  for (const p of list) for (const g of gens) if (!list.includes(after(g, p))) list.push(after(g, p));
  return list;
};
export const lots = (G, K) => {
  const out = [];
  for (const x of G) if (!out.some((l) => l.includes(x))) out.push(K.map((k) => after(x, k)));
  return out;
};
export const DIVISIONS = {
  rounds: { gens: ["120", "102"], K: ["120"] },
  exchange: { gens: ["120", "102"], K: ["102"] },
  half: { gens: ["1230", "3210"], K: ["2301"] },
  flip: { gens: ["1230", "3210"], K: ["3210"] },
  turns: { gens: ["1230", "3210"], K: ["1230"] },
};
/** The table of a division: its lots, the elements sorted, and for each pair the number of the lot of the product. */
export const table = ({ gens, K }) => {
  const L = lots(generated(gens), generated(K)), all = L.flat();
  const cells = all.map((x) => all.map((y) => L.findIndex((l) => l.includes(after(x, y)))));
  const s = L[0].length, colours = L.map((_, i) => L.map((_, j) => new Set(upto(s * s).map((k) => cells[i * s + Math.floor(k / s)][j * s + (k % s)])).size));
  return { L, all, cells, colours };
};

// floors: sets of squares, written "i,j"
export const HAT = [[1, 0], [2, 0], [3, 0], [4, 0], ...[1, 2].flatMap((j) => upto(6).map((i) => [i, j])), [2, 3], [3, 3]].map(String);
const at = (s) => s.split(",").map(Number);
/** The word of the walk round the floor, with the floor on the left, or null if the border is not one closed path without self-contact. */
export const border = (floor) => {
  const s = new Set(floor), go = {};
  for (const c of floor) {
    const [i, j] = at(c);
    for (const [n, from, to, l] of [[[i, j - 1], [i, j], [i + 1, j], "a"], [[i + 1, j], [i + 1, j], [i + 1, j + 1], "b"], [[i, j + 1], [i + 1, j + 1], [i, j + 1], "A"], [[i - 1, j], [i, j + 1], [i, j], "B"]]) {
      if (s.has(String(n))) continue;
      if (go[from]) return null;
      go[from] = [String(to), l];
    }
  }
  if (!floor.length) return null;
  const all = Object.keys(go), start = all.map(at).sort((p, q) => p[1] - q[1] || p[0] - q[0])[0].join();
  let p = start, w = "";
  do (w += go[p][1]), (p = go[p][0]);
  while (p !== start);
  return w.length === all.length ? w : null;
};
/** Letters put together and every m equal ones struck out: a list of [letter, 1 to m - 1]. */
export const short = (word, m = 3) => {
  const out = [];
  for (const l of word) {
        const k = l.toLowerCase(), e = (l === k ? 1 : m - 1) % m, last = out.at(-1);
    if (!e) continue; // m = 1: every letter is nothing
    if (last?.[0] !== k) out.push([k, e]);
    else if (!(last[1] = (last[1] + e) % m)) out.pop();
  }
  return out;
};
export const cover = (floor) => {
  const s = new Set(floor), out = [];
  const go = () => {
    if (!s.size) return true;
    const [i, j] = [...s].map(at).sort((p, q) => p[1] - q[1] || p[0] - q[0])[0];
    for (const bar of [[[i, j], [i + 1, j], [i + 2, j]], [[i, j], [i, j + 1], [i, j + 2]]].map((b) => b.map(String))) {
      if (!bar.every((c) => s.has(c))) continue;
      bar.forEach((c) => s.delete(c));
      out.push(bar);
      if (go()) return true;
      out.pop();
      bar.forEach((c) => s.add(c));
    }
    return false;
  };
  return go() ? out : null;
};
export const colours = (floor, sign) => floor.reduce((n, c) => (([i, j]) => (n[left(i + sign * j, 3)]++, n))(at(c)), [0, 0, 0]);

// walks
export const STEP = { a: [1, 0], A: [-1, 0], b: [0, 1], B: [0, -1] };
export const path = (word) => [...word].reduce((p, l) => [...p, [p.at(-1)[0] + STEP[l][0], p.at(-1)[1] + STEP[l][1]]], [[0, 0]]);
export const triple = (word) => {
  let x = 0, y = 0, A = 0;
  for (const l of word) (A += x * STEP[l][1]), (x += STEP[l][0]), (y += STEP[l][1]);
  return [x, y, A];
};
export const together = ([x, y, A], [u, v, B]) => [x + u, y + v, A + B + x * v];
/** The steps upwards less those downwards that the walk makes to the right of the square with the lower left corner (i, j), in its row.
 *  For a closed walk this says how often it goes round the square, counted with the square on the left. */
export const round = (word, i, j) => {
  let x = 0, y = 0, n = 0;
  for (const l of word) {
    if (l === "b" && y === j && x > i) n++;
    if (l === "B" && y - 1 === j && x > i) n--;
    (x += STEP[l][0]), (y += STEP[l][1]);
  }
  return n;
};

/** The same for any walk, closed by going right or left to the line x = 0 and then along it to the beginning. Together these numbers are A. */
export const around = (word, i, j) => round(word, i, j) - (i < 0 ? round(word, -Infinity, j) : 0);

// games: a heap is ["h", n], a row of pins is ["p", n], and a position is a list of them
const moves = ([kind, n]) => {
  const out = [];
  if (kind === "h") for (let k = 0; k < n; k++) out.push([["h", k]]);
  else for (const take of [1, 2]) for (let i = 0; i + take <= n; i++) out.push([["p", i], ["p", n - take - i]]);
  return out;
};
const known = {};
/** Who wins is found by trying all moves, without the theory. */
export const won = (position) => {
  const p = position.filter(([, n]) => n).sort((g, h) => (String(g) < String(h) ? -1 : 1)), name = JSON.stringify(p);
  return (known[name] ??= p.some((g, i) => moves(g).some((m) => !won([...p.slice(0, i), ...m, ...p.slice(i + 1)]))));
};
export const mex = (s) => {
  let m = 0;
  while (s.has(m)) m++;
  return m;
};
export const worth = (g) => mex(new Set(moves(g).map((m) => m.reduce((s, h) => s ^ worth(h), 0))));
export const GAMES = [["h", 1], ["h", 2], ["h", 3], ["h", 4], ["p", 1], ["p", 2], ["p", 3], ["p", 4], ["p", 5], ["p", 6]];

/** At least `least` fractions with small denominators between lo and hi, as numbers. */
export const fractions = (lo, hi, least) => {
  const out = [];
  let q = 0;
  while (out.length < least && ++q < 1e6) for (let p = Math.ceil(lo * q); p <= hi * q; p++) if (gcd(Math.abs(p), q) === 1) out.push([p, q]);
  return out;
};
export const gcd = (a, b) => (b ? gcd(b, a % b) : a);
