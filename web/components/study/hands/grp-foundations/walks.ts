// Following arrows x ↦ f(x) on a finite set: circles, and the tails that lead into them.

import { upTo } from "./groups.ts";

export interface Part {
  /** The circle, in the order of the arrows, beginning with its least member. */
  circle: number[];
  /** Everything else that ends in this circle. */
  tail: number[];
}
export function parts(f: number[]): Part[] {
  const home = (x: number) => {
    let y = x;
    for (const _ of f) y = f[y]; // now y lies on a circle
    const circle = [y];
    while (f[circle.at(-1)!] !== y) circle.push(f[circle.at(-1)!]);
    const least = circle.indexOf(Math.min(...circle));
    return [...circle.slice(least), ...circle.slice(0, least)];
  };
  const out = new Map<number, Part>();
  for (const x of upTo(f.length)) {
    const circle = home(x);
    const p = out.get(circle[0]) ?? { circle, tail: [] };
    if (!circle.includes(x)) p.tail.push(x);
    out.set(circle[0], p);
  }
  return [...out.values()].sort((a, b) => a.circle[0] - b.circle[0]);
}

/** Where to draw one part: the circle as a ring, the tails outwards. No two places are nearer than `gap`. */
export function laid(f: number[], p: Part, gap: number): Map<number, [number, number]> {
  const comes = (y: number) => p.tail.filter((x) => f[x] === y);
  const width = (y: number): number => comes(y).reduce((s, x) => s + width(x), 0) || 1;
  const l = p.circle.length;
  const total = p.circle.reduce((s, y) => s + width(y), 0);
  const ring = l === 1 ? 0 : gap / 2 / Math.sin(Math.PI / l);
  const at = new Map<number, [number, number]>();
  const put = (y: number, from: number, to: number, depth: number) => {
    const [t, r] = [((from + to) / 2) * 2 * Math.PI - Math.PI / 2, ring + depth * gap];
    at.set(y, [r * Math.cos(t), r * Math.sin(t)]);
    let a = from;
    for (const x of comes(y)) {
      const b = a + ((to - from) * width(x)) / width(y);
      put(x, a, b, depth + 1);
      a = b;
    }
  };
  let a = 0;
  for (const y of p.circle) {
    put(y, a, a + width(y) / total, 0);
    a += width(y) / total;
  }
  const all = [...at.values()];
  let near = gap;
  all.forEach(([x, y], i) => all.slice(0, i).forEach(([u, v]) => (near = Math.min(near, Math.hypot(x - u, y - v)))));
  if (near < gap) for (const [k, [x, y]] of at) at.set(k, [(x * gap) / near, (y * gap) / near]);
  return at;
}
