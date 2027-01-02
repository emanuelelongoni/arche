// What the pieces show, without the drawing.

// Chapter 1: three hidden numbers, and looks at them. The n-th look errs by less than 1/10^n.
export const hidden = [0.00037, 2.5, 0];
const err = [0.62, -0.48, 0.81, -0.77, 0.35, -0.9, 0.55, 0.7, -0.66, 0.28];
export const look = (x, n) => x + err[(n * 3 + Math.round(x * 2)) % err.length] * 10 ** -n;
/** What is known after n looks: everything strictly between these two. */
export const known = (x, n) => {
  let lo = -Infinity, hi = Infinity;
  for (let k = 1; k <= n; k++) (lo = Math.max(lo, look(x, k) - 10 ** -k)), (hi = Math.min(hi, look(x, k) + 10 ** -k));
  return [lo, hi];
};
/** Claims: is each number strictly between lo and hi one of them? And is none? */
export const claims = {
  not: { text: "$x \\ne 0$", all: (lo, hi) => lo >= 0 || hi <= 0, none: () => false },
  is: { text: "$x = 0$", all: () => false, none: (lo, hi) => lo >= 0 || hi <= 0 },
  more: { text: "$x > 0$", all: (lo) => lo >= 0, none: (lo, hi) => hi <= 0 },
  whole: { text: "$x$ is not a whole number", all: (lo, hi) => Math.floor(lo) + 1 >= hi, none: () => false },
};
export const verdict = (c, [lo, hi]) => (lo === -Infinity ? "nothing" : claims[c].all(lo, hi) ? "yes" : claims[c].none(lo, hi) ? "no" : "open");

// Chapter 2: the ball. Its place p from -1 to 1 follows p' = p(1 - p^2); near the top this is growth by e in a second.
export const place = (x, t) => {
  if (!x) return 0;
  const c = (x / Math.sqrt(1 - x * x)) * Math.exp(t);
  return c / Math.sqrt(1 + c * c);
};
export const VALLEY = 0.8;
export const downAfter = (x) => Math.max(0, Math.log(VALLEY / Math.sqrt(1 - VALLEY ** 2) / (Math.abs(x) / Math.sqrt(1 - x * x))));
/** The slider: 0 is the top, and each step away from it makes the distance ten times as large, up to 1/10. */
export const startAt = (s) => (s ? Math.sign(s) * 10 ** (Math.abs(s) - 11) : 0);

// Chapter 3: boxes. [answer, second at which it comes] or null for never. At second s the watcher has given each x < s its s - x seconds.
export const steps = (x) => {
  if (x < 1) return null;
  let n = 0;
  while (x !== 1) (x = x % 2 ? 3 * x + 1 : x / 2), n++;
  return n;
};
export const boxes = {
  A: (x) => [x + 4, 2],
  B: (x) => (x % 2 ? null : [x / 2, x + 1]),
  C: (x) => (x < 1 ? null : [steps(x), steps(x) + 1]),
  D: () => null,
};
export const seen = (b, x, s) => {
  const r = boxes[b](x);
  return r && r[1] <= s - x ? r[0] : null;
};
export const CELLS = 20;
export const watched = (b, s) => Array.from({ length: CELLS }, (_, x) => seen(b, x, s));
export const states = (b, s) => {
  const all = [];
  for (let x = 0; x < s; x++) all.push(seen(b, x, s));
  const n = all.filter((v) => v !== null).length;
  return [
    ["For the number 3 it gives 7.", all[3] === 7 ? "confirmed" : all[3] != null ? "refuted" : "open"],
    ["It gives an answer for at least ten numbers.", n >= 10 ? "confirmed" : "open"],
    ["It never gives the answer 0.", all.includes(0) ? "refuted" : "open"],
    ["It gives an answer for every number.", "open"],
  ];
};

// Chapter 4: partners. Two worlds: the fractions strictly between -w and w, and the pairs of such fractions.
const W = Math.SQRT1_2;
const gcd = (a, b) => (b ? gcd(b, a % b) : Math.abs(a));
/** The first numbers of each world, by their (common) denominator. */
export const list = (dim, upTo) => {
  const out = [];
  for (let q = 1; out.length < upTo; q++) {
    const m = Math.floor(q * W), run = [0];
    for (let p = 1; p <= m; p++) run.push(p, -p);
    if (dim === 1) for (const p of run) gcd(p, q) === 1 && out.push([p, q]);
    else for (const a of run) for (const b of run) gcd(gcd(a, b), q) === 1 && out.push([a, b, q]);
  }
  return out.slice(0, upTo);
};
export const where = (pt) => pt.slice(0, -1).map((a) => a / pt.at(-1));
const inside = (box, v) => v.every((x, i) => x > box[i][0] && x < box[i][1]);
/** The point with the smallest number in a box: smallest common denominator, then in the order of `list`. */
export const headOf = (box) => {
  for (let q = 1; q < 1e5; q++) {
    const runs = box.map(([lo, hi]) => {
      const r = [];
      for (let p = Math.floor(lo * q) + 1; p < hi * q; p++) r.push(p);
      return r.sort((a, b) => Math.abs(a) - Math.abs(b) || b - a);
    });
    if (runs.length === 1) { for (const a of runs[0]) if (gcd(a, q) === 1) return [a, q]; }
    else for (const a of runs[0]) for (const b of runs[1]) if (gcd(gcd(a, b), q) === 1) return [a, b, q];
  }
  return null;
};
export const whole = (dim) => Array.from({ length: dim }, () => [-W, W]);
/** The province number n = 1, 2, ... of a box with the head v. Round after round the box is halved towards v; what is left over is cut into 2 stretches or 4 rectangles. */
export const province = (box, v, n) => {
  const sides = 2 * box.length, k = Math.floor((n - 1) / sides), j = (n - 1) % sides;
  const at = (k) => box.map(([lo, hi], i) => [v[i] - (v[i] - lo) / 2 ** k, v[i] + (hi - v[i]) / 2 ** k]);
  const out = at(k), inn = at(k + 1);
  if (box.length === 1) return j ? [[inn[0][1], out[0][1]]] : [[out[0][0], inn[0][0]]];
  return [
    [[out[0][0], inn[0][0]], out[1]],
    [[inn[0][1], out[0][1]], out[1]],
    [inn[0], [out[1][0], inn[1][0]]],
    [inn[0], [inn[1][1], out[1][1]]],
  ][j];
};
const numberOf = (box, v, target) => {
  for (let n = 1; n < 400; n++) if (inside(province(box, v, n), target)) return n;
  return null;
};
/** The address of a point of a world. */
export const address = (dim, pt) => {
  const target = where(pt), word = [];
  let box = whole(dim);
  for (;;) {
    const h = headOf(box);
    if (!h) return null;
    const v = where(h);
    if (v.every((x, i) => Math.abs(x - target[i]) < 1e-12)) return word;
    const n = numberOf(box, v, target);
    if (!n) return null;
    word.push(n);
    box = province(box, v, n);
  }
};
export const at = (dim, word) => {
  let box = whole(dim);
  for (const n of word) box = province(box, where(headOf(box)), n);
  return { point: headOf(box), box };
};

// Chapter 5: the new ruler |x - y| + c|1/x - 1/y| on the numbers from 0 (left out) to 1.
export const ruler = (x, y, c) => Math.abs(x - y) + c * Math.abs(1 / x - 1 / y);
