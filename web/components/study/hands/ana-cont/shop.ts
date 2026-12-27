/** An amount r + s√2 with fractions r and s that have the denominator d, near x, for a price r near y. In the shop of the text 1 costs 1 and √2 costs 0. */
export function offer(x: number, y: number, d: number) {
  const r = Math.round(y * d);
  const s = Math.round(((x - r / d) / Math.SQRT2) * d);
  return { r, s, d, amount: r / d + (s / d) * Math.SQRT2, price: r / d };
}
