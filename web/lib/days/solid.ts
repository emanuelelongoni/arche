// A dodecahedron as twelve pentagons of card, joined along eleven edges. Folding all of them by the same angle closes it.
export type V = [number, number, number];
const add = (a: V, b: V): V => [a[0] + b[0], a[1] + b[1], a[2] + b[2]];
const sub = (a: V, b: V): V => [a[0] - b[0], a[1] - b[1], a[2] - b[2]];
const times = (a: V, s: number): V => [a[0] * s, a[1] * s, a[2] * s];
const dot = (a: V, b: V) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
const cross = (a: V, b: V): V => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
const unit = (a: V) => times(a, 1 / Math.hypot(...a));
export const middle = (ps: V[]) => times(ps.reduce(add), 1 / ps.length);
/** Turns p about the line through o along the unit vector k. */
const turn = (p: V, o: V, k: V, angle: number): V => {
  const q = sub(p, o);
  const c = Math.cos(angle);
  return add(o, add(add(times(q, c), times(cross(k, q), Math.sin(angle))), times(k, dot(k, q) * (1 - c))));
};
/** A half turn less the angle between two faces: arctan 2. */
export const CLOSED = Math.atan(2);

const first: V[] = Array.from({ length: 5 }, (_, i) => [Math.cos((i * 2 * Math.PI) / 5), Math.sin((i * 2 * Math.PI) / 5), 0]);
/** The next card over edge i: the mirror image in the plane of the card, folded up. */
function over(card: V[], i: number, angle: number): V[] {
  const [a, b] = [card[i], card[(i + 1) % 5]];
  const k = unit(sub(b, a));
  // A mirror image in the plane is a half turn about the edge. Its corners run the other way round, so they are listed backwards.
  const flat = card.map((p) => turn(p, a, k, Math.PI));
  return flat.map((p) => turn(p, a, k, angle)).reverse();
}
interface Hinge {
  from: number;
  edge: number;
}
/** Which card hangs on which: five round the first, then one more, its far neighbour, and the last four round that. */
const HINGES: Hinge[] = (() => {
  const found: Hinge[] = [];
  const cards = [first];
  const centres = [middle(first)];
  const heart = add(centres[0], [0, 0, inwards()]);
  /** Hangs a new card on this one, over the first edge where there is none yet, and says which card it is. */
  const hang = (from: number, wanted: (c: V) => boolean = () => true) => {
    for (let edge = 0; edge < 5; edge++) {
      const card = over(cards[from], edge, -CLOSED);
      const c = middle(card);
      if (centres.some((d) => Math.hypot(...sub(c, d)) < 0.01) || !wanted(c)) continue;
      found.push({ from, edge });
      centres.push(c);
      return cards.push(card) - 1;
    }
    throw new Error("No such card");
  };
  for (let i = 0; i < 5; i++) hang(0);
  const end = hang(hang(1), (c) => Math.hypot(...sub(sub(times(heart, 2), centres[0]), c)) < 0.01);
  for (let i = 0; i < 4; i++) hang(end);
  return found;
})();
/** From the middle of a face to the middle of the solid, for pentagons with corners at distance 1. */
function inwards() {
  const edge = 2 * Math.sin(Math.PI / 5);
  return (edge / 2) * Math.sqrt(5 / 2 + (11 / 10) * Math.sqrt(5));
}
/** The twelve cards when the folding has gone this far, from 0 to 1. */
export function fold(part: number): V[][] {
  const cards = [first];
  for (const { from, edge } of HINGES) cards.push(over(cards[from], edge, -CLOSED * part));
  return cards;
}
