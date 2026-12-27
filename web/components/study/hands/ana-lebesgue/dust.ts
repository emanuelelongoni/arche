// Sets that remain of a stick of length 1, if in each step a part is cut out of the middle of each stick.

export const DUSTS = [
  { name: "the dust of length ½", cut: (n: number, _stick: number) => 4 ** -(n + 1), length: 1 / 2 },
  { name: "cut out less", cut: (n: number, _stick: number) => 8 ** -(n + 1), length: 5 / 6 },
  { name: "always the middle third", cut: (_n: number, stick: number) => stick / 3, length: 0 },
] as const;
export type Dust = (typeof DUSTS)[number];
const DEEP = 46;

/** The length of the part of the set to the left of x. */
export function before(d: Dust, x: number) {
  if (x <= 0) return 0;
  if (x >= 1) return d.length;
  let [from, stick, mass, sum] = [0, 1, d.length as number, 0];
  for (let n = 0; n < DEEP; n++) {
    const cut = d.cut(n, stick);
    const half = (stick - cut) / 2;
    mass /= 2;
    if (x < from + half) stick = half;
    else {
      sum += mass;
      if (x <= from + half + cut) return sum;
      [from, stick] = [from + half + cut, half];
    }
  }
  return sum;
}
/** Which part of the window from x − r to x + r belongs to the set. */
export const part = (d: Dust, x: number, r: number) => (before(d, x + r) - before(d, x - r)) / (2 * r);
/** A grain near x that is not an end of a gap: the stick nearest to x after five steps, and then left, right, left, right, … */
export function grain(d: Dust, x: number) {
  let [from, stick] = [0, 1];
  for (let n = 0; n < DEEP; n++) {
    const cut = d.cut(n, stick);
    const half = (stick - cut) / 2;
    if (n < 5 ? x > from + stick / 2 : n % 2) from += half + cut;
    stick = half;
  }
  return from + stick / 2;
}
/** The right end of the left stick after the first step: the edge of the largest gap. */
export const edge = (d: Dust) => (1 - d.cut(0, 1)) / 2;
/** The gaps between a and b that are at least so long, cut off at a and b. */
export function gaps(d: Dust, a: number, b: number, least: number): [number, number][] {
  const out: [number, number][] = [];
  const go = (from: number, stick: number, n: number) => {
    const cut = d.cut(n, stick);
    if (cut < least || from > b || from + stick < a) return;
    const half = (stick - cut) / 2;
    go(from, half, n + 1);
    const [l, r] = [Math.max(a, from + half), Math.min(b, from + half + cut)];
    if (r > l) out.push([l, r]);
    go(from + half + cut, half, n + 1);
  };
  go(0, 1, 0);
  return out;
}
