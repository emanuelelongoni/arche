// The mathematics behind the pieces, without any drawing, so that check.mjs can test it.

/** The chance that a fair coin is level after 2n tosses. */
export const level = (n) => {
  let a = 1;
  for (let k = 1; k <= n; k++) a *= (2 * k - 1) / (2 * k);
  return a;
};
/** Heights of a walk, from its steps 1 and -1. */
export const heights = (steps) => steps.reduce((h, s) => (h.push(h[h.length - 1] + s), h), [0]);
export const isLevel = (steps) => heights(steps).at(-1) === 0;
export const neverBelow = (steps) => heights(steps).every((h) => h >= 0);
export const neverBack = (steps) => heights(steps).slice(1).every((h) => h !== 0);
/** The first moment at which the walk is lowest. */
export const lowest = (steps) => {
  const h = heights(steps);
  return h.indexOf(Math.min(...h));
};
/** Cut a level walk where it is lowest for the first time, turn the front part round and put it at the end. */
export const move = (steps) => {
  const k = lowest(steps);
  return [...steps.slice(k), ...steps.slice(0, k).reverse().map((s) => -s)];
};
/** Back again: the end has the height 2m, and the cut is where the walk has the height m for the last time. */
export const back = (steps) => {
  const h = heights(steps), k = h.lastIndexOf(h.at(-1) / 2);
  return [...steps.slice(k).reverse().map((s) => -s), ...steps.slice(0, k)];
};
/** A walk that never goes below its start, of even length, becomes one that never comes back: one step up in front, and the last step falls away. */
export const lift = (steps) => [1, ...steps.slice(0, -1)];

/** The chance to make one step to the left sooner or later, if a step to the right has the chance p: by walks of at most n generations. */
export const everLeft = (p, times = 100000) => {
  let x = 0;
  for (let i = 0; i < times; i++) x = 1 - p + p * x * x;
  return x;
};

/** A word in the letters a, b and their opposites A, B, with neighbours that undo each other taken away. */
export const opposite = (c) => (c === c.toLowerCase() ? c.toUpperCase() : c.toLowerCase());
export const add = (word, c) => (word.at(-1) === opposite(c) ? word.slice(0, -1) : word + c);
export const turns = (word) => [..."ab"].map((l) => [...word].filter((c) => c === l).length - [...word].filter((c) => c === l.toUpperCase()).length);

/** Moroń's rectangle as a net: six levels, nine squares. Top is 0, bottom is 5. */
export const levels = ["top", "D", "B", "C", "E", "bottom"];
export const moron = [[0, 2], [0, 1], [1, 3], [1, 4], [2, 5], [2, 3], [3, 5], [3, 4], [4, 5]];
export const right = [32, 17, 14, 10, 9, 0];
export const area = (h, on = moron.map(() => true)) => moron.reduce((s, [i, j], k) => s + (on[k] ? (h[i] - h[j]) ** 2 : 0), 0);
/** One round of settling: each inner level goes to the mean of the levels it is joined to. */
export const settle = (h, on, rounds = 1) => {
  h = [...h];
  for (let r = 0; r < rounds; r++)
    for (let i = 1; i < 5; i++) {
      const near = moron.flatMap(([a, b], k) => (!on[k] ? [] : a === i ? [h[b]] : b === i ? [h[a]] : []));
      if (near.length) h[i] = near.reduce((s, x) => s + x, 0) / near.length;
    }
  return h;
};

/** The corners of squared paper up to the distance R from home, and the streets between them. A street is named by its western or southern end and a direction. */
export const dist = (x, y) => Math.abs(x) + Math.abs(y);
export const streets = (R) => {
  const all = [];
  for (let x = -R; x <= R; x++)
    for (let y = -R; y <= R; y++) {
      if (dist(x, y) <= R && dist(x + 1, y) <= R) all.push([x, y, x + 1, y]);
      if (dist(x, y) <= R && dist(x, y + 1) <= R) all.push([x, y, x, y + 1]);
    }
  return all;
};
/** The chance h to be home before the border, at each corner, and the chance e to reach the border before coming home. */
export const chances = (R, open, rounds = 4000) => {
  const id = (x, y) => (x + R) * (2 * R + 1) + y + R, near = {}, h = {};
  for (const [a, b, c, d] of open) (near[id(a, b)] ??= []).push(id(c, d)), (near[id(c, d)] ??= []).push(id(a, b));
  const home = id(0, 0), seen = new Set([home]), todo = [home], inner = [];
  while (todo.length) for (const m of near[todo.pop()] ?? []) if (!seen.has(m)) seen.add(m), todo.push(m);
  for (const k of seen) {
    const x = Math.floor(k / (2 * R + 1)) - R, y = (k % (2 * R + 1)) - R;
    h[k] = k === home ? 1 : 0;
    if (k !== home && dist(x, y) < R) inner.push(k);
  }
  const border = [...seen].some((k) => k !== home && !inner.includes(k));
  if (!border) for (const k of inner) h[k] = 1;
  else
    for (let r = 0; r < rounds; r++) {
      let most = 0;
      for (const k of inner) {
        const v = near[k].reduce((s, m) => s + h[m], 0) / near[k].length, w = h[k] + 1.7 * (v - h[k]);
        most = Math.max(most, Math.abs(w - h[k]));
        h[k] = w;
      }
      if (most < 1e-12) break;
    }
  const at = near[home] ?? [], e = at.length ? at.reduce((s, m) => s + 1 - h[m], 0) / at.length : 0;
  return { h: (x, y) => h[id(x, y)], e, deg: at.length, product: e * at.length };
};
export const energy = (open, f) => open.reduce((s, [a, b, c, d]) => s + (f(a, b) - f(c, d)) ** 2, 0);
/** Heights that depend on the distance only: evenly falling, or falling by shares of 1/(8n-4). */
export const even = (R) => (x, y) => Math.max(0, 1 - dist(x, y) / R);
export const slow = (R) => {
  const s = [0];
  for (let n = 1; n <= R; n++) s.push(s[n - 1] + 1 / (8 * n - 4));
  return (x, y) => 1 - s[Math.min(R, dist(x, y))] / s[R];
};

/** The fan: from each end of a stage a ray in each of d directions, the rays of the stage j are 2^j long. All rays up to the stage J. */
export const fan = (d, J) => {
  let ends = [Array(d).fill(0)];
  const rays = [];
  for (let j = 0; j <= J; j++) {
    const next = [];
    for (const p of ends)
      for (let i = 0; i < d; i++) {
        const q = p.map((c, k) => (k === i ? c + 2 ** j : c));
        rays.push({ from: p, to: q, stage: j });
        next.push(q);
      }
    ends = next;
  }
  return rays;
};
/** The sum over all streets of the square of the chance that the way uses it. */
export const crowding = (d, J) => {
  let s = 0;
  for (let j = 0; j <= J; j++) s += 2 ** j / d ** (j + 1);
  return s;
};
