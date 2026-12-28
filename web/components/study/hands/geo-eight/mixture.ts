// The functions f₊ − c f₋ and f₊ + c f₋ of s = |x|², from the table, each multiplied by e^(2s).
import { MINUS, PLUS, STEP } from "./values.ts";

export const GOOD = 36 / Math.PI ** 2;
export const POINTS = PLUS.map((_, i) => i * STEP);
export const mixture = (c: number, sign: 1 | -1) => PLUS.map((v, i) => v + sign * c * MINUS[i]);

/** Whether the transform is negative just beside |x|² = 2, and on which side. */
export const side = (c: number): "below" | "above" | "nowhere" => (Math.abs(c - GOOD) < 1e-9 ? "nowhere" : c > GOOD ? "below" : "above");
