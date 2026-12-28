// The equation f(x) = s(x) + c f(2x), where s(x) is the distance to the nearest whole number.

export const tent = (x: number) => Math.abs(x - Math.round(x));
/** The walk from the function 0, after n steps: s(x) + c s(2x) + … + c^(n-1) s(2^(n-1) x). */
export function climb(c: number, n: number, x: number): number {
  let [sum, factor, at] = [0, 1, x];
  for (let k = 0; k < n; k++) {
    sum += factor * tent(at);
    factor *= c;
    at = (2 * at) % 1;
  }
  return sum;
}
