// A calculation with x = i - n among the numbers a + bi, carried out twice: with x, and with 0 in the place of x.
import { mod } from "./integers.ts";

/** The number a + bi as [a, b]. */
export type G = readonly [number, number];
/** One step: add x, subtract x, multiply by i, add 1, subtract 1. */
export type Step = "plus" | "minus" | "turn" | "up" | "down";

export const WIDE = 10;
export const HIGH = 5;
export const inPicture = ([a, b]: G) => Math.abs(a) <= WIDE && Math.abs(b) <= HIGH;
export const same = (z: G, w: G) => z[0] === w[0] && z[1] === w[1];

const zero = (v: number) => v || 0; // no -0
export function take([a, b]: G, step: Step, x: G): G {
  if (step === "turn") return [zero(-b), a];
  if (step === "up") return [a + 1, b];
  if (step === "down") return [a - 1, b];
  const s = step === "plus" ? 1 : -1;
  return [zero(a + s * x[0]), zero(b + s * x[1])];
}
/** The results of all steps, one after the other, beginning with 0. */
export const run = (steps: Step[], x: G) => steps.reduce<G>((z, s) => take(z, s, x), [0, 0]);

/** The steps as one formula. */
export function formula(steps: Step[]) {
  let [s, sum] = ["", false]; // sum: a factor behind it needs brackets
  for (const step of steps) {
    if (step === "turn") {
      if (s) [s, sum] = [`${sum ? `(${s})` : s} · i`, false];
      continue;
    }
    const [sign, term] = { plus: ["+", "x"], minus: ["−", "x"], up: ["+", "1"], down: ["−", "1"] }[step];
    if (s) [s, sum] = [`${s} ${sign} ${term}`, true];
    else [s, sum] = [sign === "−" ? `−${term}` : term, sign === "−"];
  }
  return s || "0";
}

/** The integer from 0 to n² that a + bi becomes if i is set equal to n. It is 0 exactly for the multiples of i - n. */
export const becomes = ([a, b]: G, n: number) => mod(a + n * b, n * n + 1);

/** a + bi in words. */
export function said([a, b]: G) {
  const im = b ? `${Math.abs(b) === 1 ? "" : Math.abs(b)}i` : "";
  if (!im) return `${a < 0 ? "−" : ""}${Math.abs(a)}`;
  return a ? `${a < 0 ? "−" : ""}${Math.abs(a)} ${b < 0 ? "−" : "+"} ${im}` : `${b < 0 ? "−" : ""}${im}`;
}
