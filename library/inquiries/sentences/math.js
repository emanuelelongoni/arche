// The mathematics behind the pieces. Nothing here knows about the page.
export const range = (n) => [...Array(n).keys()];
// ---- a ring: says[i] is true if the note i says that the next one is true ----
export const agrees = (says, call, i) => call[i] === (call[(i + 1) % call.length] === says[i]);
// ---- lists: list[i] are the notes that the note i calls false. A call is true, false or null ----
/** Does the call of i agree with its list? null if that is not decided. */
export function rightly(list, call, i) {
  const l = list[i].map((j) => call[j]);
  const should = l.includes(true) ? false : l.includes(null) ? null : true;
  return call[i] === null || should === null ? null : call[i] === should;
}
export const fits = (list) => range(2 ** list.length).map((m) => list.map((_, i) => !!(m >> i & 1))).filter((c) => list.every((_, i) => rightly(list, c, i)));
/** One round of the careful rules. */
export const careful = (list, call) => call.map((c, i) => (c !== null ? c : list[i].some((j) => call[j] === true) ? false : list[i].every((j) => call[j] === false) ? true : null));
export const ground = (list) => { let c = list.map(() => null); for (let n; (n = careful(list, c)).some((x, i) => x !== c[i]); ) c = n; return c; };
export const riddles = [
  [[1], [2, 0], [3], []],
  [[1], [2], [0], [0], [3, 1]],
  [[1], [2], [3], [0], [0, 2], [4, 1]],
  [[1, 2], [2, 3], [3, 4], [4, 0], [0, 1]],
  [[1, 5], [2], [3], [4], [0], []],
];
export const nets = {
  a: [[1], [2], [0, 3], [], [0], [4, 1], [5]],
  b: [[1], [0], [0, 1], [], [3], [4], [5, 0]],
  c: [[1], [2], [0], [], [3], [4, 0], [4]],
};
/** The notes beside the piles 0 … n, if one may take away a number in `take`. */
export const piles = (n, take) => range(n + 1).map((i) => take.map((t) => i - t).filter((j) => j >= 0));
/** Closed walks of odd length? */
export function oddRing(list) {
  const n = list.length;
  return range(n).some((s) => {
    let now = new Set([`${s},0`]), seen = new Set(now);
    while (now.size) {
      const next = new Set();
      for (const k of now) { const [x, p] = k.split(",").map(Number); for (const y of list[x]) { const q = `${y},${1 - p}`; if (!seen.has(q)) seen.add(q), next.add(q); } }
      now = next;
    }
    return seen.has(`${s},1`);
  });
}
// ---- degrees ----
export const degree = (list, d, i) => 1 - Math.max(0, ...list[i].map((j) => d[j]));
