/** Parts of the interval from 0 to 1, each with the distance of a point from it. */
export const SETS: { name: string; far: (x: number) => number; dots: number[]; bars: [number, number][] }[] = [
  { name: "two points", far: (x) => Math.min(Math.abs(x - 0.3), Math.abs(x - 0.8)), dots: [0.3, 0.8], bars: [] },
  { name: "0.4 < t < 0.7", far: (x) => Math.max(0, 0.4 - x, x - 0.7), dots: [], bars: [[0.4, 0.7]] },
  { name: "all 1/n", far: (x) => (x <= 0 ? 0 : Math.min(Math.abs(x - 1 / Math.max(1, Math.floor(1 / x))), Math.abs(x - 1 / (Math.floor(1 / x) + 1)))), dots: Array.from({ length: 200 }, (_, i) => 1 / (i + 1)), bars: [] },
];
export const belongs = (set: number, x: number): boolean => (set === 0 ? x === 0.3 || x === 0.8 : set === 1 ? x > 0.4 && x < 0.7 : x > 0 && Math.abs(1 / x - Math.round(1 / x)) < 1e-9);
