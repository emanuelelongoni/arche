export const N = 40;

export const NUMBERS = [
  { name: "√2", x: Math.SQRT2 },
  { name: "π", x: Math.PI },
  { name: "e", x: Math.E },
];

/** The first number to the right of 0 among x + k/n. */
export const residue = (x: number, n: number) => (((n * x) % 1) + 1) % 1 / n;

/** Whether it comes before the first one of the mirror image, which is 1/n minus it. */
export const leads = (x: number, n: number) => residue(x, n) * n < 0.5;
