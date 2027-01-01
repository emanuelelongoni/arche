export const MOMENTS = 24;

/** A history: a beginning, and a block that is then repeated. */
export type Told = { begin: number[]; block: number[] };

/**
 * The first history that begins with `past`, in this row of all histories that repeat themselves from some moment on:
 * a history is described by a beginning and a block that is repeated. Short descriptions stand first, among equally
 * long ones those with the shorter beginning, and then the order is that of the signs, with dark (0) before light (1).
 */
export function told(past: readonly number[]): Told {
  for (let size = 1; ; size++)
    for (let begin = 0; begin < size; begin++) {
      const at = (i: number) => (i < size ? i : begin + ((i - begin) % (size - begin)));
      const word: number[] = [];
      if (past.every((v, i) => (word[at(i)] ??= v) === v)) return { begin: word.slice(0, begin), block: Array.from({ length: size - begin }, (_, i) => word[begin + i] ?? 0) };
    }
}

export function believed(past: readonly number[], length = MOMENTS): number[] {
  const { begin, block } = told(past);
  return Array.from({ length }, (_, i) => (i < begin.length ? begin[i] : block[(i - begin.length) % block.length]));
}

/** The lamp of an enemy who knows the method: it always has the colour that is not named. */
export const enemy = (length = MOMENTS) =>
  Array.from({ length }).reduce<number[]>((past) => [...past, 1 - believed(past, length)[past.length]], []);

/** What is believed at each moment, and whether the forecast for this moment is wrong. */
export const forecasts = (truth: readonly number[]) =>
  truth.map((v, t) => {
    const belief = believed(truth.slice(0, t), truth.length);
    return { belief, wrong: belief[t] !== v };
  });
