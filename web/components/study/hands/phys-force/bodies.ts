/** The radii of the two circles as parts of the distance, for the masses 1 and m. */
export const circles = (m: number) => ({ light: m / (1 + m), heavy: 1 / (1 + m) });

/** What a rocket gains, in speeds of its gas, if the part f of its mass is thrown out in n equal pieces one after the other. */
export function pieces(f: number, n: number) {
  let sum = 0;
  for (let k = 0; k < n; k++) sum += f / n / (1 - (k * f) / n);
  return sum;
}
export const stream = (f: number) => -Math.log(1 - f);

/** A rocket of 100 tons that sends one ton. In each stage 8 of 9 parts are fuel and one is metal, and all stages have the same quotient of masses. */
export function staged(n: number) {
  const next = 100 ** (-1 / n);
  const quotient = 1 / (1 - (8 / 9) * (1 - next));
  const steps = Array.from({ length: n }, (_, i) => {
    const full = 100 * next ** i;
    return { full, empty: full / quotient, after: full * next };
  });
  return { quotient, steps, gain: n * Math.log(quotient) };
}
