// Triples (x, y, z) of residues modulo q, with (x, y, z)(x', y', z') = (x + x', y + y', z + z' + xy').

import { mod, upTo } from "./groups.ts";

export type Triple = [number, number, number];
export const times = (q: number, [x, y, z]: Triple, [u, v, w]: Triple): Triple => [mod(x + u, q), mod(y + v, q), mod(z + w + x * v, q)];
/** g, g², …, gⁿ. */
export function powers(q: number, g: Triple, n: number): Triple[] {
  const out = [g];
  for (const _ of upTo(n - 1)) out.push(times(q, out.at(-1)!, g));
  return out;
}
export const said = (t: Triple) => `(${t.join(", ")})`;
