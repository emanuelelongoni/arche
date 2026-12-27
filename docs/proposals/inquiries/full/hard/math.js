// The mathematics of the pieces, without a page.

// ---- dominoes [a, b] ----
export const boxes = {
  one: [[0, 1], [1, 2], [2, 2], [2, 3], [3, 0], [0, 2], [1, 4], [4, 0]],
  two: [[0, 1], [0, 2], [0, 3], [1, 2], [2, 3], [3, 4], [4, 4], [4, 1]],
  three: [[0, 1], [1, 2], [2, 0], [1, 1], [3, 4], [4, 5], [5, 3], [5, 5]],
};
export const halves = (box) => box.flat().reduce((c, x) => ((c[x] = (c[x] ?? 0) + 1), c), {});
export const odd = (box) => Object.entries(halves(box)).filter(([, n]) => n % 2).map(([x]) => +x);
export function hangs(box) {
  const seen = new Set([0]);
  for (const i of seen) box.forEach((d, j) => d.some((x) => box[i].includes(x)) && seen.add(j));
  return seen.size === box.length;
}
/** Lays domino d at an end of the row, turned if necessary, at the right end first. A row with one domino may be turned. Gives the new row or null. */
export function put(row, d) {
  if (!row.length) return [d];
  const [a, b] = d, l = row[0][0], r = row.at(-1)[1];
  if (a === r) return [...row, [a, b]];
  if (b === r) return [...row, [b, a]];
  if (b === l) return [[a, b], ...row];
  if (a === l) return [[b, a], ...row];
  return null;
}
/** The method of the text: lay on, then put in rings. The row, or null if there is none. */
export function layAll(box) {
  if (odd(box).length > 2 || !hangs(box)) return null;
  const rest = box.map((d) => [...d]);
  const run = (x) => {
    const row = [];
    for (;;) {
      const i = rest.findIndex((d) => d.includes(x));
      if (i < 0) return row;
      const [d] = rest.splice(i, 1), e = d[0] === x ? d : [d[1], d[0]];
      row.push(e);
      x = e[1];
    }
  };
  let row = run(odd(box)[0] ?? box[0][0]);
  while (rest.length) {
    const at = [...row.map((d) => d[0]), row.at(-1)[1]].findIndex((x) => rest.some((d) => d.includes(x)));
    const y = at < row.length ? row[at][0] : row.at(-1)[1];
    row = [...row.slice(0, at), ...run(y), ...row.slice(at)];
  }
  return row;
}

// ---- guests: lines [i, j] between the points 0 .. n-1 ----
export const parties = {
  one: { n: 10, lines: [[0, 1], [1, 2], [2, 3], [3, 4], [4, 0], [0, 5], [1, 6], [2, 7], [3, 8], [4, 9], [5, 7], [7, 9], [9, 6], [6, 8], [8, 5]] },
  // 0 to 3 know only people among 4 to 9
  two: { n: 10, lines: [[0, 4], [0, 5], [0, 6], [0, 9], [1, 5], [1, 6], [1, 7], [1, 8], [2, 7], [2, 8], [2, 9], [2, 4], [3, 4], [3, 6], [3, 8], [3, 9]] },
  three: { n: 10, lines: [[0, 1], [0, 2], [1, 2], [2, 3], [3, 4], [3, 5], [4, 6], [5, 6], [6, 7], [7, 8], [7, 9], [8, 9], [1, 4]] },
};
const table = (n, lines) => {
  const k = Array.from({ length: n }, () => Array(n).fill(false));
  for (const [a, b] of lines) k[a][b] = k[b][a] = true;
  return k;
};
export const know = ({ n, lines }) => table(n, lines);
/** The table of groups: can the group stand in a row with x at the end? */
export function groups({ n, lines }) {
  const k = table(n, lines), can = Array.from({ length: 1 << n }, () => 0);
  for (let g = 1; g < 1 << n; g++)
    for (let x = 0; x < n; x++) {
      if (!((g >> x) & 1)) continue;
      const rest = g & ~(1 << x);
      if (!rest) can[g] |= 1 << x;
      else for (let y = 0; y < n; y++) if (k[x][y] && (can[rest] >> y) & 1) can[g] |= 1 << x;
    }
  return can;
}
export const inRow = (party) => groups(party)[(1 << party.n) - 1] !== 0;
/** All rows, by trying. A row read backwards is counted too. */
export function rows({ n, lines }) {
  const k = table(n, lines);
  let c = 0;
  const go = (x, g) => {
    if (g === (1 << n) - 1) return void c++;
    for (let y = 0; y < n; y++) if (k[x][y] && !((g >> y) & 1)) go(y, g | (1 << y));
  };
  for (let x = 0; x < n; x++) go(x, 1 << x);
  return c;
}
/** The same number with little paper. */
export function rowsBySums({ n, lines }) {
  const k = table(n, lines);
  let sum = 0;
  for (let W = 1; W < 1 << n; W++) {
    const w = [...Array(n).keys()].filter((x) => (W >> x) & 1);
    let f = Object.fromEntries(w.map((x) => [x, 1]));
    for (let l = 1; l < n; l++) f = Object.fromEntries(w.map((x) => [x, w.reduce((s, y) => s + (k[x][y] ? f[y] : 0), 0)]));
    sum += (-1) ** (n - w.length) * w.reduce((s, x) => s + f[x], 0);
  }
  return sum;
}
/** A row, found with a machine that only says yes or no, and the number of questions. */
export function byQuestions({ n, lines }) {
  let asked = 1, left = [...lines];
  if (!inRow({ n, lines })) return { asked, left: null };
  for (const l of lines) {
    asked++;
    const less = left.filter((x) => x !== l);
    if (inRow({ n, lines: less })) left = less;
  }
  return { asked, left };
}

// ---- cards: a wish is +g ("guest g comes") or -g ("g stays away"), g = 1, 2, ... ----
export const cards = {
  two: [[1, -4], [4, -2], [1, -5], [-3, -4], [-3, 6], [2, -3], [-1, 5], [-6, 5], [-5, -1]],
  three: [[-4, -6, -1], [5, -4, -3], [4, 2, -1], [-3, 6, -5], [-2, -5, 6], [-2, 5, -1], [3, 1, -6], [2, 4, 3], [3, -6, -5], [5, 3, -2], [1, 5, 4], [2, -1, -4], [-6, -3, -2], [2, -4, 1]],
};
export const good = (list, inv) => list.every((c) => c.some((w) => inv[Math.abs(w)] === w > 0));
/** Follows what must follow from the decisions. Gives all that is settled, or a card that has failed. */
export function follow(list, given) {
  const is = { ...given };
  for (let more = true; more; ) {
    more = false;
    for (const c of list) {
      if (c.some((w) => is[Math.abs(w)] === w > 0)) continue;
      const open = [...new Set(c.filter((w) => is[Math.abs(w)] === undefined))];
      if (!open.length) return { is, failed: c };
      if (open.length === 1) (is[Math.abs(open[0])] = open[0] > 0), (more = true);
    }
  }
  return { is, failed: null };
}
/** The method for two wishes. An invitation, or null. */
export function two(list, n) {
  let is = {};
  for (let g = 1; g <= n; g++) {
    if (is[g] !== undefined) continue;
    const a = follow(list, { ...is, [g]: true });
    const b = a.failed ? follow(list, { ...is, [g]: false }) : a;
    if (b.failed) return null;
    is = b.is;
  }
  return is;
}
/** Decides, follows, goes back. Counts how often it had to go back. */
export function search(list, n) {
  let back = 0;
  const go = (given) => {
    const { is, failed } = follow(list, given);
    if (failed) return null;
    let best = null, size = 99;
    for (const c of list) {
      if (c.some((w) => is[Math.abs(w)] === w > 0)) continue;
      const open = c.filter((w) => is[Math.abs(w)] === undefined);
      if (open.length < size) (size = open.length), (best = open[0]);
    }
    if (best === null) return is;
    return go({ ...is, [Math.abs(best)]: best > 0 }) ?? (back++, go({ ...is, [Math.abs(best)]: best < 0 }));
  };
  return { is: go({}), back };
}
/** Cuts long cards. New guests get the numbers from n + 1 on. */
export function cut(list, n) {
  const out = [], todo = list.map((c) => [...c]);
  while (todo.length) {
    const c = todo.shift();
    if (c.length <= 3) out.push(c);
    else {
      n++;
      out.push([c[0], c[1], n]);
      todo.push([-n, ...c.slice(2)]);
    }
  }
  return { list: out, n };
}
export const dice = (seed) => () => (seed = (seed * 48271) % 2147483647) / 2147483647;
export function drawn(n, m, chance, size = 3) {
  return Array.from({ length: m }, () => {
    const g = new Set();
    while (g.size < size) g.add(1 + Math.floor(chance() * n));
    return [...g].map((x) => (chance() < 0.5 ? x : -x));
  });
}
/** Cards with at most one wish that somebody comes. */
export function shy(list) {
  const come = new Set();
  for (;;) {
    const c = list.find((c) => !c.some((w) => (w > 0 ? come.has(w) : !come.has(-w))));
    if (!c) return come;
    const w = c.find((w) => w > 0);
    if (w === undefined) return null;
    come.add(w);
  }
}

// ---- the jigsaw that multiplies ----
/** One tile: s, a from above, c, b, a2 from the right. */
export function tile({ s, a, c, b, a2 }) {
  const t = s + a * b + c;
  return { s, a, c, b, a2, down: [t % 2, a2], left: [t >> 1, b, a] };
}
export const kinds = () => Array.from({ length: 32 }, (_, i) => tile({ s: i & 1, a: (i >> 1) & 1, c: (i >> 2) & 1, b: (i >> 3) & 1, a2: (i >> 4) & 1 }));
/** Rows from above; in each row the place w = 0 is at the right. */
export function lay(a, b, p = 3, q = 3) {
  let top = Array.from({ length: p + q }, (_, w) => [0, w < p ? (a >> w) & 1 : 0]);
  const sheet = [];
  for (let j = 0; j < q; j++) {
    let side = [0, (b >> j) & 1, 0];
    const row = top.map(([s, x]) => {
      const t = tile({ s, a: x, c: side[0], b: side[1], a2: side[2] });
      side = t.left;
      return t;
    });
    sheet.push(row);
    top = row.map((t) => t.down);
  }
  return sheet;
}
export const below = (sheet) => sheet.at(-1).reduce((n, t, w) => n + t.down[0] * 2 ** w, 0);

// ---- tiles for a machine: rules[state][sign] = [write, state, move], states "yes" and "no" stay ----
export function tilesFor(rules, signs) {
  const out = signs.map((x) => ({ up: x, down: x, left: "", right: "" }));
  const states = new Set(["yes", "no", ...Object.keys(rules)]);
  for (const q of states)
    for (const x of signs) {
      const [y, r, m] = rules[q]?.[x] ?? [x, q === "yes" ? "yes" : "no", 0];
      out.push({ up: `${x},${q}`, down: m ? y : `${y},${r}`, left: m < 0 ? `<${r}` : "", right: m > 0 ? `>${r}` : "" });
    }
  for (const r of states) for (const x of signs) out.push({ up: x, down: `${x},${r}`, left: `>${r}`, right: "" }, { up: x, down: `${x},${r}`, left: "", right: `<${r}` });
  return out;
}
/** All ways to fill the frame: top is a list of lists of marks, bottom(mark) says what is allowed. Gives the upper rims that were used. */
export function fillings(tiles, top, height, bottom) {
  const width = top.length, found = [];
  const go = (i, above, now, first) => {
    if (i === width * height) return void found.push(first.join(" "));
    const col = i % width, row = (i - col) / width;
    const allowed = row ? [above[col]] : top[col];
    for (const t of tiles) {
      if (!allowed.includes(t.up)) continue;
      if (t.left !== (col ? now[col - 1].right : "")) continue;
      if (col === width - 1 && t.right !== "") continue;
      if (row === height - 1 && !bottom(t.down)) continue;
      const next = [...now.slice(0, col), t], f = row ? first : [...first, t.up];
      if (col === width - 1) go(i + 1, next.map((x) => x.down), [], f);
      else go(i + 1, above, next, f);
    }
  };
  go(0, [], [], []);
  return found;
}

// ---- streets ----
export const street = [[1, -2, 3], [-1, -3], [2, 3]];
/** The points and one-way lanes for cards about the guests 1 .. n. */
export function lanes(list, n) {
  const out = [], both = (a, b) => out.push([a, b], [b, a]);
  for (let g = 1; g <= n; g++) {
    const way = [`L${g}`, `r${g}.0`];
    list.forEach((_, j) => way.push(`p${g}.${j}`, `q${g}.${j}`, `r${g}.${j + 1}`));
    way.push(`R${g}`);
    for (let i = 1; i < way.length; i++) both(way[i - 1], way[i]);
    for (const e of [`L${g}`, `R${g}`]) out.push([`S${g}`, e], [e, `S${g + 1}`]);
  }
  list.forEach((c, j) => c.forEach((w) => {
    const g = Math.abs(w), [x, y] = w > 0 ? ["p", "q"] : ["q", "p"];
    out.push([`${x}${g}.${j}`, `K${j}`], [`K${j}`, `${y}${g}.${j}`]);
  }));
  return out;
}
/** All walks along the lanes through all points. */
export function walks(out, most = 1e9) {
  const next = {};
  for (const [a, b] of out) (next[a] ??= []).push(b), (next[b] ??= []);
  const all = Object.keys(next), used = new Set(), found = [], way = [];
  const go = (x) => {
    used.add(x), way.push(x);
    if (way.length === all.length) found.push([...way]);
    else {
      // a point that nobody can enter any more ends the search here
      const lost = all.filter((v) => !used.has(v) && !out.some(([a, b]) => b === v && (a === x || !used.has(a))));
      if (!lost.length) for (const y of next[x]) if (!used.has(y) && found.length < most) go(y);
    }
    used.delete(x), way.pop();
  };
  for (const x of all) if (!out.some(([, b]) => b === x) || all.every((v) => out.some(([, b]) => b === v))) go(x);
  return found;
}
/** Which cards does a choice of directions reach, and in which street first? */
export const reached = (list, right) => list.map((c) => c.find((w) => right[Math.abs(w) - 1] === w > 0) ?? null);

// ---- guards ----
export const museum = { n: 11, lines: [[0, 1], [0, 2], [0, 3], [1, 4], [1, 2], [2, 5], [3, 5], [3, 6], [4, 7], [5, 7], [5, 8], [6, 8], [7, 9], [8, 10], [9, 10], [2, 4]] };
export function post(lines, k, here = []) {
  let cases = 0;
  const go = (at, k) => {
    const l = lines.find(([a, b]) => !at.includes(a) && !at.includes(b));
    if (!l) return cases++, at;
    if (!k) return cases++, null;
    return go([...at, l[0]], k - 1) ?? go([...at, l[1]], k - 1);
  };
  return { at: go(here, k), cases };
}

// ---- sums ----
export function reach(amounts, target) {
  const tick = Array(target + 1).fill(false);
  tick[0] = true;
  for (const a of amounts) for (let t = target; t >= a; t--) if (tick[t - a]) tick[t] = true;
  return tick[target];
}
/** Numbers for cards: one place for each guest, then one for each card. */
export function numbers(list, n) {
  const size = n + list.length, at = (i) => 10n ** BigInt(size - 1 - i), out = [];
  for (let g = 1; g <= n; g++) for (const w of [g, -g]) out.push(at(g - 1) + list.reduce((s, c, j) => s + (c.includes(w) ? at(n + j) : 0n), 0n));
  list.forEach((_, j) => out.push(at(n + j), at(n + j)));
  let target = 0n;
  for (let i = 0; i < size; i++) target += at(i) * (i < n ? 1n : 3n);
  return { out, target };
}
