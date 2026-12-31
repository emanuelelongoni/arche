// The four paths through the point i, and what the map z -> -1/z makes of them.
export type Z = [number, number];
export interface Path {
  name: string;
  /** Which path the image belongs to. */
  to: number;
  at: (t: number) => Z;
  /** What stands under the integral here, and what it has become after the exchange. */
  here: string;
}
const seg =
  (a: number) =>
  (t: number): Z => [a * (1 - t), t];
/** `t` runs from 0 to 1, without 0; on the last path 1/t is the height. */
export const PATHS: Path[] = [
  { name: "from −1 to i", to: 2, at: seg(-1), here: "Φ(z + 1)" },
  { name: "from 0 to i", to: 3, at: seg(0), here: "−2Φ(z)" },
  { name: "from 1 to i", to: 0, at: seg(1), here: "Φ(z − 1)" },
  { name: "from i upwards", to: 1, at: (t) => [0, 1 / t], here: "2ϱ(z)" },
];
/** −1/z */
export const turned = ([x, y]: Z): Z => {
  const n = x * x + y * y;
  return [-x / n, y / n];
};
