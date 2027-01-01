// Four ways to store a year x, the number of a month y and a day z, and what they answer.
export type Day = [number, number, number];
export interface Calendar {
  name: string;
  /** What is stored, as one writes it. */
  shows: (d: Day) => string;
  /** The first entry of what is stored, or null if it is no pair. */
  first: (d: Day) => string | null;
}
export const inOne = ([x, y, z]: Day) => (x * 12 + y - 1) * 31 + z - 1;
export const outOf = (n: number): Day => [Math.floor(n / 372), (Math.floor(n / 31) % 12) + 1, (n % 31) + 1];
export const CALENDARS: Calendar[] = [
  { name: "((x, y), z)", shows: ([x, y, z]) => `((${x}, ${y}), ${z})`, first: ([x, y]) => `(${x}, ${y})` },
  { name: "(x, (y, z))", shows: ([x, y, z]) => `(${x}, (${y}, ${z}))`, first: ([x]) => `${x}` },
  { name: "(z, (y, x))", shows: ([x, y, z]) => `(${z}, (${y}, ${x}))`, first: ([, , z]) => `${z}` },
  { name: "one number", shows: (d) => `${inOne(d)}`, first: () => null },
];
