/** The slow wave with −n ≤ j ≤ n for which a grid with N = 2n + 1 points takes the wave `i`. */
export const slow = (i: number, N: number) => {
  const n = (N - 1) / 2;
  return ((((i + n) % N) + N) % N) - n;
};

export const SHAPES: { name: string; f: (x: number) => number }[] = [
  { name: "A smooth one", f: (x) => Math.exp(Math.sin(x)) },
  { name: "A sharp peak", f: (x) => 3 / (5 - 4 * Math.cos(x - Math.PI)) },
  { name: "A corner", f: (x) => Math.abs((((x % (2 * Math.PI)) + 2 * Math.PI) % (2 * Math.PI)) - Math.PI) },
  { name: "A jump", f: (x) => (((x % (2 * Math.PI)) + 2 * Math.PI) % (2 * Math.PI) < Math.PI ? 1 : 0) },
];

export type Share = { j: number; re: number; im: number };

/** The shares γ_j for 0 ≤ j ≤ n of the slow waves in the values on the grid. For a real function γ_{−j} is the conjugate. */
export function shares(values: number[]): Share[] {
  const N = values.length;
  return Array.from({ length: (N + 1) / 2 }, (_, j) => {
    let [re, im] = [0, 0];
    values.forEach((v, l) => {
      const t = (2 * Math.PI * ((j * l) % N)) / N;
      re += v * Math.cos(t);
      im -= v * Math.sin(t);
    });
    return { j, re: re / N, im: im / N };
  });
}

export const grid = (f: (x: number) => number, N: number) => Array.from({ length: N }, (_, l) => f((2 * Math.PI * l) / N));

/** The sum of the slow waves with these shares at x. */
export const sum = (g: Share[], x: number) => g.reduce((s, { j, re, im }) => s + (j ? 2 : 1) * (re * Math.cos(j * x) - im * Math.sin(j * x)), 0);

/** The value at x of the straight lines from point to point. */
export function straight(values: number[], x: number) {
  const N = values.length;
  const t = (x / (2 * Math.PI)) * N;
  const l = Math.min(N - 1, Math.floor(t));
  return values[l] + (t - l) * (values[(l + 1) % N] - values[l]);
}

/** The largest errors between the points, looked for at `fine` places. */
export function errors(f: (x: number) => number, N: number, fine = 1200) {
  const v = grid(f, N);
  const g = shares(v);
  let [waves, lines] = [0, 0];
  for (let i = 0; i < fine; i++) {
    const x = (2 * Math.PI * (i + 0.5)) / fine;
    waves = Math.max(waves, Math.abs(sum(g, x) - f(x)));
    lines = Math.max(lines, Math.abs(straight(v, x) - f(x)));
  }
  return { waves, lines, g };
}
