import { dec } from "../numbers.ts";

/** A number with at most two decimals. A whole number is written without any, and what is 0 up to rounding is 0. */
export const short = (x: number, places = 2) => {
  const s = dec(Math.abs(x) < 1e-9 ? 0 : x, places);
  return Math.abs(x - Math.round(x)) < 1e-9 ? s.replace(/\.0+$/, "") : s;
};
