// The mathematics behind the pieces, without a page, so that check.mjs can test it.

export const pairs = (n) => Array.from({ length: n }, (_, j) => Array.from({ length: j }, (_, i) => [i, j])).flat();
export const triples = (n) => pairs(n).flatMap(([i, j]) => Array.from({ length: n - j - 1 }, (_, k) => [i, j, j + 1 + k]));

/** Triangles of one colour; `of(i, j)` with i < j is the colour, 0 for none yet. */
export const oneColoured = (n, of) => triples(n).filter(([a, b, c]) => of(a, b) && of(a, b) === of(b, c) && of(a, b) === of(a, c));
/** Corners at which two colours meet. */
export const mixed = (n, of) => {
  const at = (a, b) => (a < b ? of(a, b) : of(b, a));
  return triples(n).reduce((s, [a, b, c]) => s + [[a, b, c], [b, a, c], [c, a, b]].filter(([x, y, z]) => at(x, y) && at(x, z) && at(x, y) !== at(x, z)).length, 0);
};

/** A largest group in which `are(a, b)` holds for all pairs. */
export function largest(all, are) {
  let best = [];
  const grow = (got, rest) => {
    if (got.length > best.length) best = got;
    rest.forEach((v, i) => got.length + rest.length - i > best.length && grow([...got, v], rest.slice(i + 1).filter((u) => are(u, v))));
  };
  grow([], all);
  return best;
}
export const round = (n, a, b) => Math.min(Math.abs(a - b), n - Math.abs(a - b));
/** Friends if the distance on a circle with n places is in `near`: a largest group of friends and one of strangers. */
export function circle(n, near) {
  const all = Array.from({ length: n }, (_, i) => i), are = (a, b) => near.includes(round(n, a, b));
  return [largest(all, are), largest(all, (a, b) => !are(a, b))];
}

/** Rules for who is friends with whom among the numbers from 1 to 255. */
const gcd = (a, b) => (b ? gcd(b, a % b) : a);
const coin = (a, b) => {
  let h = Math.imul(a * 1009 + b, 2654435761);
  h = Math.imul(h ^ (h >>> 15), 2246822519);
  return ((h ^ (h >>> 13)) >>> 7) & 1;
};
export const rules = {
  coins: (a, b) => coin(Math.min(a, b), Math.max(a, b)) === 1,
  factor: (a, b) => gcd(a, b) > 1,
  tables: (a, b) => Math.floor((Math.sqrt(8 * a - 7) - 1) / 2) === Math.floor((Math.sqrt(8 * b - 7) - 1) / 2),
};

/** Twice the area to the left of the way a, b, c; positive if one turns to the left (y grows upwards). */
export const turn = ([a, b], [c, d], [e, f]) => (c - a) * (f - b) - (d - b) * (e - a);
/** A convex polygon with as many corners as possible among the points, as places in the list, in order. */
export function convex(pts) {
  let best = [];
  // begin at the lowest corner, always turn to the left, and come back with a turn to the left
  pts.forEach((s, i) => {
    const up = pts.map((_, j) => j).filter((j) => j !== i && (pts[j][1] > s[1] || (pts[j][1] === s[1] && pts[j][0] > s[0])));
    up.sort((a, b) => Math.atan2(pts[a][1] - s[1], pts[a][0] - s[0]) - Math.atan2(pts[b][1] - s[1], pts[b][0] - s[0]));
    const go = (way, from) => {
      if (way.length > best.length) best = way;
      for (let k = from; k < up.length; k++) {
        const [p, q] = way.slice(-2);
        if (way.length < 2 || turn(pts[p], pts[q], pts[up[k]]) > 0) go([...way, up[k]], k + 1);
      }
    };
    go([i], 0);
  });
  return best;
}
export const inLine = (pts) => triples(pts.length).find((t) => turn(...t.map((i) => pts[i])) === 0);

/** Two numbers of the list with the sum n, or null. They may be equal. */
export const sum = (list, n) => {
  const x = list.find((v) => 2 * v <= n && list.includes(n - v));
  return x ? [x, n - x] : null;
};

/** The place at which the pattern of five aims: a finished row in the block, or { u, v, w }, places from 0. */
export function aim(p) {
  const [u, v] = pairs(3).find(([a, b]) => p[a] === p[b]);
  const w = 2 * v - u;
  return { u, v, w, done: p[w] === p[u] };
}

/** Lines of a board with three cells to a side: words with stars, and all lines if `bent`. Cells are numbers in base 3. */
export function lines(n, bent) {
  const words = Array.from({ length: n }).reduce((all) => all.flatMap((w) => ["0", "1", "2", "*", ...(bent ? ["-"] : [])].map((c) => w + c)), [""]);
  const seen = new Map();
  for (const w of words) {
    if (!w.includes("*")) continue;
    const cells = [0, 1, 2].map((j) => [...w].reduce((s, c) => 3 * s + (c === "*" ? j : c === "-" ? 2 - j : +c), 0));
    seen.set([...cells].sort((a, b) => a - b).join(), cells);
  }
  return [...seen.values()];
}

/** The last digit of x in base p that is not 0. */
export const digit = (x, p) => (x % p ? x % p : digit(x / p, p));
/** Positive x, y, z up to `top` of one colour with ax + by = cz, the smallest z first, or null. If b is 0, y is 0. */
export function solution([a, b, c], colour, top) {
  for (let z = 1; z <= top; z++)
    for (let x = 1; a * x <= c * z && x <= top; x++) {
      if (!b && a * x === c * z && colour(x) === colour(z)) return [x, 0, z];
      const y = b && (c * z - a * x) / b;
      if (y > 0 && Number.isInteger(y) && y <= top && colour(x) === colour(z) && colour(y) === colour(z)) return [x, y, z];
    }
  return null;
}
/** Can one choose some of the coefficients a, b, -c, at least one, with the sum 0? */
export const free = ([a, b, c]) => a === c || b === c || a + b === c;
