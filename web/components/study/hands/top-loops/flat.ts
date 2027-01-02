import { cis, mul, type C } from "./leash.ts";

/** The wind at the place z of the equator, as a complex number w = i·a − b (a to the east, b to the north). It makes k turns. */
export const wind = (k: number, t: number): C => mul([0, 1], cis(k * t));
/** The arrow in the northern picture. */
export const north = (k: number, t: number): C => mul(cis(t), wind(k, t));
/** The arrow in the southern picture: the part to the north has the other sign. */
export const south = (k: number, t: number): C => {
  const [a, b] = wind(k, t);
  return mul(cis(t), [-a, b]);
};
