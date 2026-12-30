type Point = [number, number];
export const hull: (points: Point[]) => Point[];
export const bounded: (hull: Point[]) => Point[] | null;
