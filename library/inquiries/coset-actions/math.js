// What the pieces calculate. Nothing here touches the page.
export const upto = (n) => Array.from({ length: n }, (_, i) => i);
export const factorial = (n) => upto(n).reduce((a, i) => a * (i + 1), 1);
export const permutations = (n) => (n ? permutations(n - 1).flatMap((p) => upto(n).map((i) => [...p.slice(0, i), n - 1, ...p.slice(i)])) : [[]]);
export const after = (g, h) => h.map((x) => g[x]);
export const inverse = (g) => {
  const r = [];
  g.forEach((x, i) => (r[x] = i));
  return r;
};
export const isRest = (g) => g.every((x, i) => x === i);
export const cycles = (g) => {
  const seen = new Set(), out = [];
  g.forEach((_, i) => {
    const c = [];
    for (let j = i; !seen.has(j); j = g[j]) seen.add(j), c.push(j);
    if (c.length) out.push(c);
  });
  return out;
};
/** All moves that a few moves generate. */
export const closure = (gens) => {
  const list = [upto(gens[0].length)], seen = new Set([list[0].join()]);
  for (const g of list) for (const h of gens) {
    const k = after(h, g);
    if (!seen.has(k.join())) seen.add(k.join()), list.push(k);
  }
  return list;
};

// teams 0 to 5, matches as "01", days and schedules as sorted lists
export const match = (x, y) => `${Math.min(x, y)}${Math.max(x, y)}`;
const pairings = (l) => (l.length ? l.slice(1).flatMap((x) => pairings(l.slice(1).filter((y) => y !== x)).map((r) => [match(l[0], x), ...r])) : [[]]);
export const DAYS = pairings(upto(6)).map((d) => d.sort().join(" "));
export const SCHEDULES = (() => {
  const out = [];
  const go = (s, i) => {
    if (s.length === 5) return out.push([...s].sort());
    const taken = new Set(s.flatMap((d) => d.split(" ")));
    for (let j = i; j < 15; j++) if (!DAYS[j].split(" ").some((m) => taken.has(m))) go([...s, DAYS[j]], j + 1);
  };
  go([], 0);
  return out;
})();
export const moveDay = (g, d) => d.split(" ").map((m) => match(g[+m[0]], g[+m[1]])).sort().join(" ");
/** Where a move of the teams leads the six schedules. */
export const onSchedules = (g) => SCHEDULES.map((s) => {
  const t = s.map((d) => moveDay(g, d)).sort().join();
  return SCHEDULES.findIndex((u) => u.join() === t);
});

// shuffles of 2n cards: where the card at the place i goes
export const topStays = (n) => upto(2 * n).map((i) => (i < n ? 2 * i : 2 * (i - n) + 1));
export const topSecond = (n) => upto(2 * n).map((i) => (i < n ? 2 * i + 1 : 2 * (i - n)));
export const turned = (n) => upto(2 * n).map((i) => (i < n ? 2 * i : 4 * n - 1 - 2 * i));
export const reversed = (n) => upto(2 * n).map((i) => 2 * n - 1 - i);
export const couples = (g) => upto(g.length / 2).map((i) => Math.min(g[i], g.length - 1 - g[i]));
export const shuffled = (pack, g) => {
  const next = [];
  pack.forEach((card, i) => (next[g[i]] = card));
  return next;
};
/** The schedule that both perfect shuffles of twelve cards keep. */
export const KEPT = ["01 25 34", "02 14 35", "03 12 45", "04 15 23", "05 13 24"];

// a chain of subgroups, each leaving one more thing alone
export const chain = (gens) => {
  const n = gens[0].length, levels = upto(n).map((i) => ({ [i]: upto(n) })), queue = [...gens];
  while (queue.length) {
    let g = queue.pop(), i = 0;
    while (i < n && levels[i][g[i]]) g = after(inverse(levels[i][g[i]]), g), i++;
    if (i === n) continue;
    levels[i][g[i]] = g;
    for (const level of levels) for (const t of Object.values(level)) if (!isRest(t)) queue.push(after(t, g), after(g, t));
  }
  return levels;
};
/** How far one gets when one undoes g card by card: n if g can be reached. */
export const sifted = (levels, g) => {
  let i = 0;
  while (i < g.length && levels[i][g[i]]) g = after(inverse(levels[i][g[i]]), g), i++;
  return { step: i, place: i < g.length ? g[i] : null };
};
export const PACKS = {
  couples: { name: "Six couples", gens: [couples(topStays(6)), couples(topSecond(6))] },
  eight: { name: "Eight cards, perfect shuffles", gens: [topStays(4), topSecond(4)] },
  perfect: { name: "Twelve cards, perfect shuffles", gens: [topStays(6), topSecond(6)] },
  turned: { name: "Twelve cards, turned shuffle", gens: [turned(6), reversed(6)] },
};

// voting
/** A way to write m as a sum of divisors of n that are larger than 1, or null. */
export const asSum = (m, n) => {
  if (m === 0) return [];
  for (let d = m; d > 1; d--) if (n % d === 0) {
    const rest = asSum(m - d, n);
    if (rest && !(rest[0] > d)) return [d, ...rest];
  }
  return null;
};
/** Lists of n voters that no fair rule can decide, for a sum of divisors. */
export const undecided = (sum, n) => {
  const z = [];
  for (const d of sum) {
    const o = z.length;
    for (let i = 0; i < d; i++) z.push(o + ((i + 1) % d));
  }
  const lists = [upto(z.length)];
  for (let l = after(z, lists[0]); !isRest(l); l = after(z, l)) lists.push(l);
  return { z, lists: upto(n).map((i) => lists[i % lists.length]) };
};

// two figures of seven tiles: the corners opposite to the sides a, b, c
export const FIGURES = [
  [[[0, 0], [1, 0], [0, 1]], [[-1, 1], [-1, 0], [0, 1]], [[0, 0], [-1, 0], [0, 1]], [[0, 0], [1, 0], [0, -1]], [[-1, 1], [-1, 2], [-2, 1]], [[-2, 0], [-1, 0], [-2, 1]], [[-1, 1], [-1, 0], [-2, 1]]],
  [[[0, 0], [1, 0], [0, 1]], [[1, 1], [1, 2], [0, 1]], [[1, 1], [1, 0], [0, 1]], [[1, 1], [1, 0], [2, 1]], [[-1, -1], [-1, 0], [0, -1]], [[0, 0], [1, 0], [0, -1]], [[0, 0], [-1, 0], [0, -1]]],
];
/** Through the side s of each tile: the number of the tile behind it, or of the tile itself. */
export const DOORS = FIGURES.map((tiles) => upto(3).map((s) => {
  const side = (t) => t.filter((_, k) => k !== s).map(String).sort().join("|");
  return tiles.map((t, i) => {
    const j = tiles.findIndex((u, k) => k !== i && side(u) === side(t));
    return j < 0 ? i : j;
  });
}));
export const TRIPLES = ["246", "145", "347", "123", "257", "167", "356"].map((t) => [...t].map((x) => x - 1));
/** Where a walk through the sides leads from each tile. */
export const walk = (figure, word) => word.reduce((at, s) => at.map((i) => DOORS[figure][s][i]), upto(7));
export const home = (at) => at.filter((x, i) => x === i).length;
