/** Falls from rest through air that stands still. Lengths in metres, times in seconds, masses in kilograms. */
export const G = 9.8;

export type Push = "square" | "speed" | "none";

/**
 * The way after the time t. The body has the final speed √(G l) by the square, where l = m / k, and the same one for n = 1 if the
 * push goes with v. With n bodies nested into one another the mass is n times as large and the push is the same.
 */
export function way(push: Push, l: number, t: number, n = 1) {
  if (push === "none") return (G / 2) * t * t;
  if (push === "square") {
    const u = t * Math.sqrt(G / (n * l));
    // log cosh u, written so that it does not overflow.
    return n * l * (u + Math.log1p(Math.exp(-2 * u)) - Math.LN2);
  }
  const W = n * Math.sqrt(G * l);
  const tau = W / G;
  return W * (t + tau * Math.expm1(-t / tau));
}

/** The time in which the way h > 0 is fallen. */
export function arrives(push: Push, l: number, h: number, n = 1) {
  if (push === "none") return Math.sqrt((2 * h) / G);
  // By the square: cosh(t / τ) = e^(h / (n l)).
  if (push === "square") {
    const x = h / (n * l);
    return Math.sqrt((n * l) / G) * (x + Math.log1p(Math.sqrt(-Math.expm1(-2 * x))));
  }
  let a = 0;
  let b = Math.sqrt((2 * h) / G);
  while (way(push, l, b, n) < h) b *= 2;
  for (let i = 0; i < 60; i++) {
    const c = (a + b) / 2;
    if (way(push, l, c, n) < h) a = c;
    else b = c;
  }
  return b;
}

/** By how much n nested cases from the height `high` come in later than a single one from the height `low`. */
export const late = (push: Push, l: number, n: number, high: number, low: number) => arrives(push, l, high, n) - arrives(push, l, low);

/** The height from which n cases must fall to arrive together with a single one from the height `low`. */
export const together = (push: Push, l: number, n: number, low: number) => way(push, l, arrives(push, l, low), n);

/** The bodies of the text, with the length l = m / k, all estimated. */
export const BODIES = {
  case: { name: "a paper case", l: 0.2, width: 0.07 },
  drop: { name: "a drop of rain", l: 4, width: 0.002 },
  tennis: { name: "a tennis ball", l: 50, width: 0.067 },
  steel: { name: "a steel ball", l: 185, width: 0.01 },
};

/** What the air takes in a fall from the height h: the part of the final speed that is reached, and the time it costs. */
export function air(l: number, h: number) {
  const free = arrives("none", l, h);
  const t = arrives("square", l, h);
  return { free, t, lost: t - free, part: Math.sqrt(-Math.expm1((-2 * h) / l)), speed: Math.sqrt(G * l) * Math.sqrt(-Math.expm1((-2 * h) / l)) };
}
