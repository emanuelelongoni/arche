import type { ReactNode } from "react";
import { Scrub, signed } from "../kit";
import { mod } from "../nt-division/whole";
import { free, isSquareMod, symbol, type Place } from "./symbol";

export const at = (v: Place) => (v ? String(v) : "∞");
/** An integer other than 0, to be dragged from -max to max. */
export const Coefficient = ({ value, max, label, on }: { value: number; max: number; label: string; on: (v: number) => void }) => (
  <Scrub value={value > 0 ? value - 1 : value} min={-max} max={max - 1} px={10} label={label} show={(i) => signed(i >= 0 ? i + 1 : i)} on={(i) => on(i >= 0 ? i + 1 : i)} />
);
/** ax² + by² as one writes it; the first sign only if it is a minus. */
export function form(a: number, b: number, x = "x", y = "y") {
  const n = (v: number) => (Math.abs(v) === 1 ? "" : Math.abs(v));
  return (
    <>
      {a < 0 && "−"}
      {n(a)}
      <i>{x}</i>² {b < 0 ? "−" : "+"} {n(b)}
      <i>{y}</i>²
    </>
  );
}
/** Why z² = ax² + by² fails at a place, or why not. */
export function why(a0: number, b0: number, v: Place): ReactNode {
  const [a, b] = [free(a0), free(b0)];
  const ok = symbol(a, b, v) > 0;
  if (!v) return ok ? "not both numbers are negative" : "both numbers are negative";
  if (v === 2) {
    if (a % 2 === 0 || b % 2 === 0) return "by the rules for −1, 2 and 5";
    return ok ? `${mod(a, 4) === 1 ? signed(a) : signed(b)} leaves the remainder 1 modulo 4` : "both leave the remainder 3 modulo 4";
  }
  if (a % v && b % v) return "both are units";
  const n = a % v ? a : b % v ? b : (-a * b) / v / v;
  return (
    <>
      {signed(n)}
      {!(a % v) && !(b % v) && `, which is −ab/${v * v},`} is {isSquareMod(n, v) ? "" : "not "}a square modulo {v}
    </>
  );
}
