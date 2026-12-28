// Closed surfaces made of triangles, each with a sign: what is left of the sum of their borders.
export interface Surface {
  /** Each triangle with its corners in order. */
  triangles: string[][];
}
export const TETRAHEDRON: Surface = { triangles: ["bcd", "acd", "abd", "abc"].map((t) => [...t]) };
const five = [0, 1, 2, 3, 4];
const n = (i: number) => String(i % 5);
/** The projective plane with six corners: five triangles around c, and the band of the other five. */
export const PROJECTIVE: Surface = { triangles: [...five.map((i) => ["c", n(i), n(i + 1)]), ...five.map((i) => [n(i), n(i + 1), n(i + 3)])] };

/** The coefficient of each edge, written from the smaller name to the larger, in the sum of the borders with these signs. */
export function left({ triangles }: Surface, signs: readonly number[]) {
  const edges = new Map<string, number>();
  triangles.forEach(([x, y, z], i) => {
    for (const [p, q] of [[x, y], [y, z], [z, x]]) {
      const [e, s] = p < q ? [p + q, 1] : [q + p, -1];
      edges.set(e, (edges.get(e) ?? 0) + s * signs[i]);
    }
  });
  return edges;
}
