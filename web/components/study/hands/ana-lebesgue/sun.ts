// A graph of straight pieces over 0, 1, 2, …, given by its heights there.

export const at = (h: readonly number[], x: number) => {
  const i = Math.min(Math.floor(x), h.length - 2);
  return h[i] + (h[i + 1] - h[i]) * (x - i);
};
/** The shade when the sun rises on the right: the points between the ends with something higher to their right, as disjoint open intervals from left to right. */
export function shade(h: readonly number[]): [number, number][] {
  const out: [number, number][] = [];
  let top = h[h.length - 1]; // the highest place to the right
  let joined = false; // the right end of the next piece lies in the shade itself
  for (let i = h.length - 2; i >= 0; i--) {
    const [l, r] = [h[i], h[i + 1]];
    const from = l < r || top > l ? i : top > r ? i + (l - top) / (l - r) : l > r && top === l ? i : null;
    if (from !== null) {
      if (joined) out[0][0] = from;
      else out.unshift([from, i + 1]);
    }
    joined = top > l;
    top = Math.max(top, l);
  }
  return out;
}
/** The way up and the way down until the x-th corner. */
export function ways(h: readonly number[], x = h.length - 1) {
  let [up, down] = [0, 0];
  for (let i = 0; i < x; i++) {
    up += Math.max(0, h[i + 1] - h[i]);
    down += Math.max(0, h[i] - h[i + 1]);
  }
  return { up, down };
}
