import { mod } from "../lin-shared/exact.ts";

/** The hours x with a·x = b, on a clock with n hours. */
export const hours = (n: number, a: number, b: number) => Array.from({ length: n }, (_, x) => x).filter((x) => mod(a * x - b, n) === 0);
