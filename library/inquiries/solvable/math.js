// The arithmetic behind the pieces, and the sentences that they say.
// A clockwork is given by the sizes of its wheels, from the top. A move is a list: for each wheel a row of numbers,
// one for every setting of the wheels above it, that say by how much the wheel is turned.

/** The number of a setting a_1, ..., a_i among all settings of the first i wheels. */
export const place = (m, a, i = a.length) => a.slice(0, i).reduce((s, x, j) => s * m[j] + x, 0);
export const setting = (m, n) => {
  const a = [];
  for (let i = m.length - 1; i >= 0; i--) {
    a[i] = n % m[i];
    n = Math.floor(n / m[i]);
  }
  return a;
};
const rows = (m) => m.map((_, i) => m.slice(0, i).reduce((s, x) => s * x, 1));
export const size = (m) => m.reduce((s, x) => s * x, 1);
export const press = (m, move, a) => a.map((x, i) => (x + move[i][place(m, a, i)]) % m[i]);
/** From a rearrangement of the settings that is known to be a move back to its rows. */
const read = (m, f) => rows(m).map((n, i) => Array.from({ length: n }, (_, k) => {
  const a = [...setting(m.slice(0, i), k), ...m.slice(i).map(() => 0)];
  return (f(a)[i] - a[i] + m[i]) % m[i];
}));
export const after = (m, x, y) => read(m, (a) => press(m, y, press(m, x, a)));
export const undo = (m, x) => {
  const back = [];
  for (let n = 0; n < size(m); n++) back[place(m, press(m, x, setting(m, n)))] = setting(m, n);
  return read(m, (a) => back[place(m, a)]);
};
/** Do x, do y, undo x, undo y. */
export const remainder = (m, x, y) => after(m, after(m, x, y), after(m, undo(m, x), undo(m, y)));
export const chance = (m, rnd) => rows(m).map((n, i) => Array.from({ length: n }, () => rnd(m[i])));
export const turns = (move) => move.map((r) => r.some((x) => x !== 0));
/** The settings on the way from a until it comes back. */
export const way = (m, move, a) => {
  const list = [a];
  for (let b = press(m, move, a); b.join() !== a.join(); b = press(m, move, b)) list.push(b);
  return list;
};

export const three = [2, 2, 2];
export const wayWords = (n, back) => (back ? (n === 8 ? "Back after $8$ presses. It has gone through all settings." : `Back after $${n}$ ${n === 1 ? "press" : "presses"}. The other settings were not reached.`) : n ? `$${n}$ ${n === 1 ? "press" : "presses"} so far.` : "Set the lamps of the rule, then press.");

/** Plans of a knockout: lists of 2^k names. */
export const flip = (list, from, half) => [...list.slice(0, from), ...list.slice(from + half, from + 2 * half), ...list.slice(from, from + half), ...list.slice(from + 2 * half)];
export const normal = (list) => {
  if (list.length === 1) return list;
  const h = list.length / 2, a = normal(list.slice(0, h)), b = normal(list.slice(h));
  return a.join() < b.join() ? [...a, ...b] : [...b, ...a];
};
export const samePlan = (a, b) => normal(a).join() === normal(b).join();

/** The four wheels of the rounds, and what is said. */
export const four = [2, 3, 2, 2];
export const roundWords = (k, moves) => {
  const first = [0, 1, 2, 3].findIndex((i) => moves.some((x) => turns(x)[i])), still = first < 0 ? 4 : first; // the wheels above the first one that turns
  if (!k) return "Sixteen moves. No remainder has been formed yet.";
  const n = `After ${k} ${k === 1 ? "round" : "rounds"} ${moves.length === 1 ? "one move is" : `${moves.length} moves are`} left.`;
  return still === 4 ? `${n} No wheel turns any more.` : `${n} ${still === 1 ? "The first wheel stands" : `The first ${still} wheels stand`} still in all of them.`;
};

/** Rearrangements: g[i] is the place of the thing i. `mul(h, g)` does g first. */
export const mul = (h, g) => g.map((x) => h[x]);
const e4 = [0, 1, 2, 3], gens = [[1, 0, 2, 3], [1, 2, 0, 3], [2, 3, 0, 1], [1, 0, 3, 2]];
const power = (g, n) => (n ? mul(g, power(g, n - 1)) : g.map((_, i) => i));
export const fromDigits = (a) => a.reduce((g, x, i) => mul(g, power(gens[i], x)), e4);
const table = new Map(Array.from({ length: 24 }, (_, n) => [fromDigits(setting(four, n)).join(), setting(four, n)]));
export const digits = (g) => table.get(g.join());
export const swaps = [[1, 0, 2, 3], [0, 2, 1, 3], [0, 1, 3, 2]];
export const bookWords = (old, now) => {
  const d = now.map((x, i) => (x - old[i] + four[i]) % four[i]);
  return `The wheels were turned by ${d.map((x) => `$${x}$`).join(", ")}, from the top.`;
};

/** The ring p -> q -> r -> p on five places, as what is left after n rounds; the list holds the 2^n rings chosen at the beginning. */
export const ring = ([p, q, r]) => {
  const g = [0, 1, 2, 3, 4];
  g[p] = q;
  g[q] = r;
  g[r] = p;
  return g;
};
const invert = (g) => {
  const h = [];
  g.forEach((x, i) => (h[x] = i));
  return h;
};
export const parts = ([p, q, r]) => {
  const [u, v] = [0, 1, 2, 3, 4].filter((x) => x !== p && x !== q && x !== r);
  return [[r, p, u], [q, p, v]];
};
export const chosen = (c, n) => (n ? parts(c).flatMap((x) => chosen(x, n - 1)) : [c]);
export const left5 = (a, b) => mul(invert(b), mul(invert(a), mul(b, a)));
export const play = (list) => {
  let now = list.map(ring);
  while (now.length > 1) now = Array.from({ length: now.length / 2 }, (_, i) => left5(now[2 * i], now[2 * i + 1]));
  return now[0];
};
export const ringText = (c) => `$${[...c, c[0]].map((x) => x + 1).join(" \\to ")}$`;
export const nestedWords = (n, steps) => `${n} ${n === 1 ? "round" : "rounds"}: ${2 ** n} ${n ? "rings of three are" : "ring of three is"} chosen, and ${steps} ${steps === 1 ? "is" : "are"} carried out one after the other. At the end three books have been passed round: the ring $1 \\to 2 \\to 3 \\to 1$ is left.`;

/** The lock with wheels of the sizes 4 and 5. */
export const lock = [4, 5];
export const A = [[1], [0, 0, 0, 0]];
export const B = [[0], [0, 1, 2, 3].map((a) => 3 ** a % 5)];
export const lockWords = (a, n) => (a[0] || a[1] ? `$${n}$ ${n === 1 ? "press" : "presses"}. The wheels show $${a[0]}$ and $${a[1]}$.` : `Open, after $${n}$ ${n === 1 ? "press" : "presses"}.`);

/** The machine with t and r, and its parts. */
export const machine = (s, key) => (key === "t" ? 1 - s : 0);
export const partsOf = ([wheel, sw], key) => (key === "t" ? [1 - wheel, sw] : [wheel, wheel]);
export const forgetWords = (s, [w, m]) => `The machine is ${s ? "odd" : "even"}. The wheel shows $${w}$ and the switch $${m}$: ${w === m ? "the same, so even" : "different, so odd"}.`;

/** The proof about machines: a machine is a list of buttons, each a list of states. The parts show g, r (with the wrong state g[r]) and the true state. */
export const wrongStep = (f, q) => {
  const free = f.map((_, i) => i).filter((c) => !f.includes(c));
  return free.length ? { set: free[0] } : { turn: f, to: f[q] };
};
