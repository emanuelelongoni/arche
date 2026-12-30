// The numbers game, rooms, mirrors, pancakes: plain functions without a page.
export const row = (n) => Array.from({ length: n }, (_, i) => [i - 1, i + 1].filter((j) => j >= 0 && j < n));
export const ring = (n) => Array.from({ length: n }, (_, i) => [(i + n - 1) % n, (i + 1) % n]);
/** The middle is the place 0. Then come the arms, each from the middle outwards. */
export const arms = (...lengths) => {
  const nb = [[]];
  for (const p of lengths) for (let k = 0, last = 0; k < p; k++) nb.push([last]), nb[last].push(nb.length - 1), (last = nb.length - 1);
  return nb;
};
export const press = (nb, x, v) => x.map((a, i) => (i === v ? -a : a + (nb[v].includes(i) ? x[v] : 0)));
export const bad = (x) => x.flatMap((a, i) => (a < 0 ? [i] : []));
/** One play. `pick` chooses among the places with a negative number. After `most` presses it gives up. */
export const play = (nb, x, pick = (l) => l[0], most = 2000) => {
  const pressed = [];
  for (;;) {
    const l = bad(x);
    if (!l.length) return { end: x, pressed };
    if (pressed.length >= most) return null;
    const v = pick(l);
    pressed.push(x[v]), (x = press(nb, x, v));
  }
};
export const heights = (x) => x.reduce((h, a) => [...h, h.at(-1) + a], [0]);
export const wrongPairs = (h) => h.reduce((s, a, j) => s + h.slice(j + 1).filter((b) => b < a).length, 0);
/** Families of wrong pairs on the staircase of a ring with a positive sum. */
export const wrongFamilies = (x) => {
  const n = x.length, S = x.reduce((a, b) => a + b, 0), h = heights(x).slice(1), at = (i) => h[i % n] + S * Math.floor(i / n), far = n * (2 + Math.ceil((Math.max(...h) - Math.min(...h)) / S));
  let s = 0;
  for (let j = 0; j < n; j++) for (let k = j + 1; k < j + far; k++) if (at(k) < at(j)) s++;
  return s;
};
const many = (n, one, more = one + "s") => `${n} ${n === 1 ? one : more}`;
export const rowSay = (x, n) => (bad(x).length ? (n ? `${many(n, "press", "presses")} so far.` : "Press a negative number.") : `No number is negative. The game is over after ${many(n, "press", "presses")}.`);
export const ringSay = (x, n) => {
  if (!bad(x).length) return `No number is negative. The game is over after ${many(n, "press", "presses")}.`;
  return `The sum is ${String(x.reduce((a, b) => a + b, 0)).replace("-", "−")}. ${n ? many(n, "press", "presses") + " so far." : "Press a negative number."}`;
};
// The park with straight walls: a x + b y = c. `rooms` cuts the sheet into its rooms.
export const walls = [[1, 0.28, 262], [1, -0.55, 268], [0.16, 1, 226], [-0.42, 1, 60], [0.75, 1, 640]];
export const side = (w, [x, y]) => (w[0] * x + w[1] * y > w[2] ? 1 : 0);
export const rooms = (W, sheet) => {
  let list = [{ sign: "", p: sheet }];
  for (const w of W) {
    const v = ([x, y]) => w[0] * x + w[1] * y - w[2], half = (p, s) => p.flatMap((a, i) => {
      const b = p[(i + 1) % p.length], u = v(a) * s, t = v(b) * s, out = u >= 0 ? [a] : [];
      if (u * t < 0) out.push([0, 1].map((k) => a[k] + ((b[k] - a[k]) * u) / (u - t)));
      return out;
    });
    list = list.flatMap(({ sign, p }) => [["1", 1], ["0", -1]].map(([c, s]) => ({ sign: sign + c, p: half(p, s) })).filter((r) => r.p.length > 2));
  }
  return list;
};
export const differ = (a, b) => [...a].filter((c, i) => c !== b[i]).length;
/** The bent park: rooms by hand. Left and right have the same signs. The first sign: above the straight wall. The second one: inside the bent one. */
export const bent = { signs: { left: "10", top: "11", right: "10", under: "01", below: "00" }, doors: { left: ["top", "below"], right: ["top", "below"], top: ["left", "right", "under"], under: ["top", "below"], below: ["left", "right", "under"] } };
export const parkSay = (apart, home, steps, change) => {
  if (home) return `You are at home, after ${many(steps, "door")}.`;
  const now = apart === 0 ? "No wall separates you from home, and yet you are not there." : `${many(apart, "wall separates", "walls separate")} you from home.`;
  return change === undefined ? now : `${change < 0 ? "A good door." : "This door looked bad."} ${now}`;
};
// Three mirrors: the point has the three numbers x, y, z with the sum 1.
export const between = (t) => t.reduce((s, x) => s + (x > 0 ? Math.max(0, Math.ceil(x - 1e-9) - 1) : Math.max(0, Math.ceil(-x - 1e-9))), 0);
export const fold = (t, i) => t.map((x, j) => (j === i ? -x : x + t[i]));
export const foldSay = (t, n) => {
  const w = between(t), at = t.every((x) => x >= -1e-9);
  return at ? (n ? `You are at home after ${many(n, "reflection")}.` : "The point is at home. Pull it away.") : `${many(w, "wall", "walls")} between the point and home. ${n ? many(n, "reflection") + " so far." : "Which walls of home separate it from home?"}`;
};
// Pancakes, from top to bottom.
export const turn = (s, k) => [...s.slice(0, k).reverse(), ...s.slice(k)];
export const gaps = (s) => s.flatMap((a, i) => (Math.abs(a - (s[i + 1] ?? s.length + 1)) === 1 ? [] : [i]));
export const sorted = (s) => s.every((a, i) => a === i + 1);
export const fewest = (s) => {
  let now = [s], seen = new Set([String(s)]), n = 0;
  while (!now.some(sorted)) {
    now = now.flatMap((t) => t.slice(1).map((_, i) => turn(t, i + 2))).filter((t) => !seen.has(String(t)) && seen.add(String(t)));
    n++;
  }
  return n;
};
export const stacks = [[3, 5, 2, 4, 1], [4, 2, 1, 3], [2, 4, 3, 1], [4, 6, 2, 5, 1, 3]];
export const cakeSay = (s, n, before) => {
  const g = gaps(s).length;
  if (sorted(s)) return `Sorted after ${many(n, "turn")}.`;
  const good = s.slice(1).filter((_, i) => gaps(turn(s, i + 2)).length < g).length;
  return `${before === undefined ? "" : g < before ? "This closed a gap. " : g > before ? "This opened a gap. " : "The number of gaps is the same. "}${many(g, "gap")}, ${many(n, "turn")} so far.${good ? "" : " No turn closes a gap now."}`;
};
export const armSay = (x, n, lost) => (!bad(x).length ? `The game is over after ${many(n, "press", "presses")}.` : lost ? `${n} presses, and still there are negative numbers.` : n ? `${many(n, "press", "presses")} so far.` : "Press a negative number, or let the piece press.");
