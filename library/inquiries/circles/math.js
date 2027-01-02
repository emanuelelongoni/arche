// The mathematics of the pieces, without a page. Points are pairs [x, y].
export const RAD = Math.PI / 180;
export const range = (n, a = 0) => Array.from({ length: Math.max(0, n) }, (_, i) => a + i);
export const len = ([x, y]) => Math.hypot(x, y);
export const sub = (a, b) => [a[0] - b[0], a[1] - b[1]];
export const far = (a, b) => len(sub(a, b));
export const say = (x, d = 3) => {
  const s = Math.abs(x) >= 1e6 ? x.toExponential(2) : x.toFixed(d);
  return (/^-0\.?0*$/.test(s) ? s.slice(1) : s).replace("-", "−");
};
/** A small distance in words: never 0.0000000. */
export const small = (x) => (x < 1e-7 ? "less than 0.0000001" : say(x, x < 1e-3 ? 7 : 4));
export const many = (n, one, more = one + "s") => `${n} ${n === 1 ? one : more}`;

// Mirrors: a circle { c, r }, or the line of all x with x·n = h, for a vector n of length 1.
export const circle = (x, y, r) => ({ c: [x, y], r });
export const wall = (n, h) => ({ n, h });
/** The point ∞. A round mirror exchanges it with its centre, and it lies on every line. */
export const INFINITY = [Infinity, Infinity];
export const finite = (z) => z.every(Number.isFinite);
export function reflect(m, z) {
  if (!finite(z)) return m.n ? INFINITY : [...m.c];
  if (m.n) {
    const t = 2 * (z[0] * m.n[0] + z[1] * m.n[1] - m.h);
    return [z[0] - t * m.n[0], z[1] - t * m.n[1]];
  }
  const d = sub(z, m.c), k = (m.r * m.r) / (d[0] ** 2 + d[1] ** 2), out = [m.c[0] + k * d[0], m.c[1] + k * d[1]];
  return finite(out) ? out : INFINITY;
}
/** The image of the circle k in the round mirror m, if k does not go through the centre of m. */
export function reflectCircle(m, k) {
  const d = sub(k.c, m.c), t = (m.r * m.r) / (d[0] ** 2 + d[1] ** 2 - k.r * k.r);
  return { c: [m.c[0] + t * d[0], m.c[1] + t * d[1]], r: Math.abs(t) * k.r };
}

// Two flat mirrors at the angles 0 and a, a raisin at the angle t (degrees).
const turn = (x) => ((x % 360) + 360) % 360;
export const same = (a, b) => { const d = turn(a - b); return Math.min(d, 360 - d) < 1e-6; };
/** The angles of all images that need at most n reflections, each once. */
export function between(a, t, n) {
  const out = [turn(t)];
  for (const first of [0, 1]) {
    let x = t;
    for (let k = 0; k < n; k++) {
      x = turn((k + first) % 2 ? 2 * a - x : -x);
      if (out.some((y) => same(x, y))) break;
      out.push(x);
    }
  }
  return out;
}
/** Does the next reflection give nothing new any more? */
export const over = (a, t, n) => between(a, t, n).length === between(a, t, n + 1).length;
export const inRoom = (list, a) => list.filter((x) => x > 1e-6 && x < a - 1e-6);
export const sayWedge = (a, t, n) => {
  const all = between(a, t, n), k = inRoom(all, a).length;
  return `With at most ${many(n, "reflection")} there ${all.length === 1 ? "is 1 raisin" : `are ${all.length} raisins`}, the first one included. ${k === 1 ? "Only the first one stands" : `${k} of them stand`} between the two mirrors. ${over(a, t, n) ? "No others will come." : "There will be more."}`;
};

// Two round mirrors of radius 1 with the centres 0 and d.
export const twoMirrors = (d) => [circle(0, 0, 1), circle(d, 0, 1)];
/** The images in the order of the chain that begins with the mirror `first`. */
export function chain(mirrors, z, n, first) {
  const out = [];
  // the outermost reflection is the one in `first`. If the open discs are disjoint and z is outside both, each image is behind this mirror
  for (let k = 1; k <= n; k++) {
    let x = z;
    for (let j = k - 1; j >= 0; j--) x = reflect(mirrors[(first + j) % 2], x);
    out.push(x);
  }
  return out;
}
export const crowd = (d) => (d < 2 ? [] : d === 2 ? [[1, 0]] : [[(d - Math.sqrt(d * d - 4)) / 2, 0], [(d + Math.sqrt(d * d - 4)) / 2, 0]]);
export const sayTwo = (d, z, n) => {
  if (d < 2) return `The mirrors cross at an angle of ${say(Math.acos(Math.abs(1 - (d * d) / 2)) / RAD, 1)}°. All images lie on one circle or line, and they do not come to rest anywhere on it.`;
  const last = chain(twoMirrors(d), z, n, 0).at(-1), goal = crowd(d)[0], e = n ? far(last, goal) : 0;
  const where = !n ? "" : ` In the left mirror, the image after ${many(n, "reflection")} is ${small(e)} away from the point where they crowd.`;
  return (d === 2 ? "The mirrors touch." : `The mirrors are apart. The gap is ${say(d - 2, 2)}.`) + where;
};

// Charges on two balls of radius 1 with the centres at the distance D: place in the own ball and size, for one chain.
export function charges(D, n) {
  const out = [[0, 1]];
  for (let k = 0; k < n; k++) { const [x, q] = out[k]; out.push([1 / (D - x), -q / (D - x)]); }
  return out;
}
export const total = (list) => list.reduce((s, [, q]) => s + q, 0);
/** Potential at the point z, for both chains. The centres are [0, 0] and [D, 0]. */
export const potential = (D, list, z) => list.reduce((s, [x, q], k) => {
  const a = [x, 0], b = [D - x, 0], [p, r] = k % 2 ? [b, a] : [a, b];
  return s + q / far(z, p) + q / far(z, r);
}, 0);
/** The charge on each ball for D > 2, up to the 4000th image (the error is less than 1/4002), and for D = 2 its limit from above. */
export const limit = (D) => {
  if (!(D >= 2)) throw new RangeError("the balls overlap");
  return D === 2 ? Math.LN2 : total(charges(D, 4000));
};
export const sayBalls = (D, n) => {
  const l = charges(D, n), p = potential(D, l, [-1, 0]);
  return `${n ? `With ${many(n, "image")} of each first charge` : "With only the two first charges"}, the charges in each ball make ${say(total(l), 5)} together. The potential at the far left of the left ball is ${say(p, 5)}, and it should be 1.`;
};

// Three touching mirrors over the real line.
export const THREE = [wall([1, 0], 0), wall([1, 0], 1), circle(0.5, 0, 0.5)];
export const behind = (z) => (z[0] < -1e-9 ? 0 : z[0] > 1 + 1e-9 ? 1 : far(z, [0.5, 0]) < 0.5 - 1e-9 ? 2 : -1);
/** The way home, as a list of mirrors. */
export function wayHome(z, most = 500) {
  const way = [];
  for (let k = behind(z); k >= 0 && way.length < most; k = behind(z)) (way.push(k), (z = reflect(THREE[k], z)));
  return way;
}
/** All walls over the interval from 0 to 1: pairs of neighbours p/q, r/s, each wall with a width of at least e. */
export function walls(e, p = 0, q = 1, r = 1, s = 1) {
  return 1 / (q * s) < e ? [] : [[p, q, r, s], ...walls(e, p, q, p + r, q + s), ...walls(e, p + r, q + s, r, s)];
}
/** Does the reflection in the mirror k of THREE lift the point z (1), lower it (-1) or keep its height (0)? */
export const rise = (k, z) => { const t = 1 - 4 * ((z[0] - 0.5) ** 2 + z[1] ** 2); return k < 2 || Math.abs(t) < 1e-12 ? 0 : Math.sign(t); };
/** A way from a first point [{ z }], with the mirror k as the next one. The same mirror twice leads back to the very point before, without new rounding. */
export const go = (way, k) => (way.at(-1).k === k ? way.slice(0, -1) : [...way, { k, z: reflect(THREE[k], way.at(-1).z) }]);
export const NAMES = ["the left line", "the right line", "the circle"];
/** A positive height in words: never 0.0000. */
export const sayHeight = (h) => (h < 1e-4 ? "greater than 0 and less than 0.0001" : say(h, 4));
export const sayRoom = (z, steps, last) => {
  const b = behind(z);
  return `${last}The point is at ${say(z[0])} ${z[1] < 5e-4 ? "+ a little i" : `+ ${say(z[1])}i`}, and its height is ${sayHeight(z[1])}. ${b < 0 ? `It is at home after ${many(steps, "reflection")}.` : `It is behind ${NAMES[b]}.`}`;
};

// Addresses. An interval is [p, q, r, s] for p/q < r/s.
export const TOP = [0, 1, 1, 1];
export const corner = ([p, q, r, s]) => [p + r, q + s];
export const down = ([p, q, r, s], letter) => (letter === "L" ? [p, q, p + r, q + s] : [p + r, q + s, r, s]);
export function address(x, n) {
  let i = TOP, w = "";
  for (let k = 0; k < n; k++) {
    const [a, b] = corner(i), t = x * b - a;
    if (Math.abs(t) < 1e-9) break;
    w += t < 0 ? "L" : "R";
    i = down(i, w.at(-1));
  }
  return { word: w, at: i };
}
export const runs = (w) => (w.match(/L+|R+/g) ?? []).map((r) => [r[0], r.length]);
export const sayWord = (w) => (w ? runs(w).map(([l, n]) => (n < 4 ? l.repeat(n) : `${n} × ${l}`)).join(", ") : "still empty");
/** The digits of the continued fraction of p/q with whole numbers 0 < p < q, exact. The last one is at least 2. */
export const euclid = (p, q) => (p ? [Math.floor(q / p), ...euclid(q % p, p)] : []);
/** An estimate of the first digits of an irrational 0 < x < 1. The rounding errors grow, and for a fraction the end is not found reliably: use euclid. */
export function digits(x, n) {
  const out = [];
  while (out.length < n && x > 1e-9) { const a = Math.floor(1 / x); out.push(a); x = 1 / x - a; }
  return out;
}

// Three mirrors of radius 1 whose centres form an equilateral triangle with the side d, around 0.
export const trio = (d) => [90, 210, 330].map((w) => circle((d / Math.sqrt(3)) * Math.cos(w * RAD), (d / Math.sqrt(3)) * Math.sin(w * RAD), 1));
/** The discs with n letters: { word, c, r }. */
export function discs(d, n) {
  const m = trio(d);
  let level = m.map((k, i) => ({ word: [i], ...k }));
  for (let j = 1; j < n; j++) level = m.flatMap((k, i) => level.filter((x) => x.word[0] !== i).map((x) => ({ word: [i, ...x.word], ...reflectCircle(k, x) })));
  return level;
}
export const sayDust = (d, n) => {
  const l = discs(d, n), big = 2 * Math.max(...l.map((x) => x.r)), sum = l.reduce((s, x) => s + 2 * x.r, 0);
  return `${d === 2 ? "The mirrors touch." : `The distance of the centres is ${say(d, 2)}.`} There are ${l.length} discs with ${many(n, "letter")}. The largest has ${big < 1e-6 ? "a diameter of less than a millionth" : "the diameter " + say(big, big < 1e-3 ? 6 : 4)}. All their diameters together make ${sum < 1e-3 ? "less than a thousandth" : say(sum, 3)}.`;
};

// Two raisins and a die.
export const reduce = (throws) => throws.reduce((w, k) => (w.at(-1) === k ? w.slice(0, -1) : [...w, k]), []);
// Equal neighbours are crossed out first: far out in a word the rounding errors would grow on the way back.
export const front = (m, throws, z) => reduce(throws).reduce((x, k) => reflect(m[k], x), z);
export const back = (m, throws, z) => reduce(throws).reduceRight((x, k) => reflect(m[k], x), z);
export const sayDie = (m, throws, z) => {
  const n = throws.length;
  if (!n) return "Both raisins lie in the middle.";
  const before = throws.slice(0, -1), a = far(front(m, throws, z), front(m, before, z)), b = far(back(m, throws, z), back(m, before, z)), w = reduce(throws);
  const d = (x) => `by ${small(x)}`;
  return `${many(n, "throw")}, the last one was ${throws.at(-1) + 1}. It moved the left raisin ${d(a)} and the right one ${d(b)}. Without equal neighbours the word has ${many(w.length, "letter")}${w.length ? ` and begins with ${w.slice(0, 8).map((x) => x + 1).join(" ")}` : ""}.`;
};

// Four coins that touch each other, the first one around the others, and the four mirrors, each perpendicular to three of them.
export const COINS = [circle(0, 0, 1), circle(-0.5, 0, 0.5), circle(0.5, 0, 0.5), circle(0, 2 / 3, 1 / 3)];
const touch = (a, b) => { const d = sub(b.c, a.c), l = len(d), t = a.r / l; return [a.c[0] + t * d[0], a.c[1] + t * d[1]]; };
const through = ([a, b, c]) => {
  const D = 2 * (a[0] * (b[1] - c[1]) + b[0] * (c[1] - a[1]) + c[0] * (a[1] - b[1]));
  if (Math.abs(D) < 1e-9) { const d = sub(b, a), l = len(d), n = [-d[1] / l, d[0] / l]; return wall(n, n[0] * a[0] + n[1] * a[1]); }
  const q = (p) => p[0] ** 2 + p[1] ** 2, x = (q(a) * (b[1] - c[1]) + q(b) * (c[1] - a[1]) + q(c) * (a[1] - b[1])) / D, y = (q(a) * (c[0] - b[0]) + q(b) * (a[0] - c[0]) + q(c) * (b[0] - a[0])) / D;
  return circle(x, y, far([x, y], a));
};
/** The mirror that leaves all coins but the k-th in their places. */
export const MIRRORS = COINS.map((_, k) => { const [a, b, c] = COINS.filter((_, i) => i !== k); return through([touch(a, b), touch(a, c), touch(b, c)]); });
const carry = (m, k) => (m.n ? { c: reflect(m, k.c), r: k.r } : reflectCircle(m, k));
/** The new coins of each step: images by words without equal neighbours. */
export function coins(n) {
  const out = [COINS.slice(1)];
  // a set of four coins that touch, and the four mirrors that belong to it
  let level = [{ four: COINS, mirrors: MIRRORS, last: -1 }];
  for (let j = 0; j < n; j++) {
    const next = [];
    for (const { four, mirrors, last } of level) for (let i = 0; i < 4; i++) if (i !== last) {
      const m = mirrors[i], four2 = four.map((k, t) => (t === i ? carry(m, k) : k)), mirrors2 = four2.map((_, k) => { const [a, b, c] = four2.filter((_, t) => t !== k); return through([touchAny(a, b), touchAny(a, c), touchAny(b, c)]); });
      next.push({ four: four2, mirrors: mirrors2, last: i });
    }
    out.push(next.map((x) => x.four[x.last]));
    level = next;
  }
  return out;
}
/** Where two coins touch, whichever of them is around the other. */
const touchAny = (a, b) => (a.r >= b.r ? touch(a, b) : touch(b, a));
export const left = (list) => 1 - list.flat().reduce((s, k) => s + k.r * k.r, 0);
export const sayCoins = (n) => {
  const l = coins(n), all = l.flat().length;
  return `After ${many(n, "step")} there are ${all} coins inside the large one. They leave ${say(100 * left(l), 1)} per cent of it free. The smallest has the radius ${say(Math.min(...l.at(-1).map((k) => k.r)), 5)}.`;
};
