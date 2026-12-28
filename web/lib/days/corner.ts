// Regular polygons of one kind around a corner, and what the gap between them says.
export const SHAPES = { 3: "triangles", 4: "squares", 5: "pentagons", 6: "hexagons" } as const;
export type Sides = keyof typeof SHAPES;
export const NAMES: Record<string, string> = { "3 3": "the tetrahedron", "3 4": "the octahedron", "3 5": "the icosahedron", "4 3": "the cube", "5 3": "the dodecahedron" };
export const angle = (sides: number) => 180 - 360 / sides;
export interface Corner {
  gap: number;
  /** If the solid closes: how many corners and faces it has. */
  corners?: number;
  faces?: number;
  name?: string;
}
export function cornerOf(sides: Sides, many: number): Corner {
  const gap = 360 - many * angle(sides);
  if (gap <= 0) return { gap };
  const corners = 720 / gap;
  return { gap, corners, faces: (corners * many) / sides, name: NAMES[`${sides} ${many}`] };
}
