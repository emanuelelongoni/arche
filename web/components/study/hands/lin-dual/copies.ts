/** An amount in kilograms, copied into a price with a unit of which `per` make a kilogram, and copied back. */
export const copied = (kg: number, per: number) => {
  const amount = kg * per;
  // The number `amount` becomes the price of one unit, and a kilogram has `per` units.
  return { amount, perKilo: amount * per, back: amount / per };
};
