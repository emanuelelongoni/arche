import { add, mul, power, powers, size, type Field } from "./gf.ts";

/** The digits k0, k1, … of the exponent of x to the base a. The element 0 has the digits 0, and 1 is a^(2^n − 1). */
export const exponentDigits = (f: Field, x: number) => {
  const k = x === 0 ? 0 : powers(f, 2).indexOf(x) || size(f) - 1;
  return Array.from({ length: f.n }, (_, i) => Math.floor(k / 2 ** i) % 2);
};
export const fromExponentDigits = (f: Field, d: number[]) => {
  const k = d.reduce((s, c, i) => s + c * 2 ** i, 0);
  return k === 0 ? 0 : power(f, 2, k);
};

const turns = (f: Field, b: number) => Array.from({ length: f.n }, (_, i) => power(f, b, 2 ** i));
export const fromCoordinates = (f: Field, b: number, c: number[]) => turns(f, b).reduce((s, y, i) => (c[i] ? add(f, s, y) : s), 0);
const all = (f: Field) => Array.from({ length: size(f) }, (_, k) => Array.from({ length: f.n }, (_, i) => Math.floor(k / 2 ** i) % 2));

/** The first power a^k with k ≥ 1 for which b, b², b⁴, … is a basis. Only over the field with two elements. */
export const normalExponent = (f: Field) => {
  for (let k = 1, b = 2; ; k++, b = mul(f, b, 2)) if (new Set(all(f).map((c) => fromCoordinates(f, b, c))).size === size(f)) return k;
};
export const coordinates = (f: Field, b: number, x: number) => all(f).find((c) => fromCoordinates(f, b, c) === x)!;
