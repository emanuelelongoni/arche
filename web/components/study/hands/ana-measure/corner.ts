/** The integral of (x² − y²)/(x² + y²)² over the unit square without the rectangle 0 < x < a, 0 < y < b. It depends on a : b only. */
export const without = (a: number, b: number) => Math.PI / 4 - Math.atan2(a, b);
