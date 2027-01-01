/* Polynomials X^4 + p X^2 + q X + r with integers p, q, r from -12 to 12: their real factors of degree 2, and their roots.
   This is made for the ranges of the controls, not for all integers: with large coefficients rounding would spoil the cases. All results are rounded numbers. */
export type C = [number, number];

/** The different real roots of z^3 + a z^2 + b z + c, approximately, for the cubics that belong to the quartics above, and for a = 0 with integers b, c from -13 to 13. */
export function cubic(a: number, b: number, c: number): number[] {
  // D is 27 times the discriminant. In these ranges it is calculated with integers below 2^53, so it is exact and the cases can be told apart.
  const P = a * a - 3 * b;
  const R = 2 * a ** 3 - 9 * a * b + 27 * c;
  const D = 4 * P ** 3 - R * R;
  if (P === 0 && R === 0) return [-a / 3];
  if (D === 0) return [(-a - R / P) / 3, (-a + R / P / 2) / 3].map((z) => Math.round(z * 1e9) / 1e9);
  if (D < 0) {
    const s = Math.sqrt(-D);
    const u = Math.cbrt((-R + (R > 0 ? -s : s)) / 2);
    return [(-a + u + P / u) / 3];
  }
  const w = Math.acos(-R / (2 * Math.sqrt(P) ** 3)) / 3;
  return [0, 1, 2].map((k) => (-a + 2 * Math.sqrt(P) * Math.cos(w + (2 * Math.PI * k) / 3)) / 3);
}

/** All ways to write the polynomial as (X^2 - yX + u)(X^2 + yX + v) with real y >= 0, up to the order, with approximate y, u, v. */
export function factors(p: number, q: number, r: number): { y: number; u: number; v: number }[] {
  const out: { y: number; u: number; v: number }[] = [];
  for (const z of cubic(2 * p, p * p - 4 * r, -q * q))
    if (z > 1e-7) {
      const y = Math.sqrt(z);
      out.push({ y, u: (z + p + q / y) / 2, v: (z + p - q / y) / 2 });
    }
  if (q === 0 && p * p >= 4 * r) out.push({ y: 0, u: (p + Math.sqrt(p * p - 4 * r)) / 2, v: (p - Math.sqrt(p * p - 4 * r)) / 2 });
  return out;
}

/** The two roots of X^2 - yX + u. */
export function two(y: number, u: number): [C, C] {
  const d = y * y - 4 * u;
  const e = Math.abs(d) < 1e-9 ? 0 : Math.sqrt(Math.abs(d)) / 2;
  return d < 0 ? [[y / 2, e], [y / 2, -e]] : [[y / 2 + e, 0], [y / 2 - e, 0]];
}

export function roots(p: number, q: number, r: number): C[] {
  const { y, u, v } = factors(p, q, r)[0];
  return [...two(y, u), ...two(-y, v)];
}
