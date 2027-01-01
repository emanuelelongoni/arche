export const MOMENTS = 24;

/**
 * The first history that begins with `past`, in this row of all histories that repeat themselves from some moment on:
 * a history is described by a beginning and a block that is repeated. Short descriptions stand first, among equally
 * long ones those with the shorter beginning, and then the order is that of the signs, with dark (0) before light (1).
 */
export function believed(past: readonly number[], length = MOMENTS): number[] {
  for (let size = 1; ; size++)
    for (let begin = 0; begin < size; begin++) {
      const at = (i: number) => (i < size ? i : begin + ((i - begin) % (size - begin)));
      const word: (number | undefined)[] = Array(size).fill(undefined);
      if (past.every((v, i) => (word[at(i)] ??= v) === v)) return Array.from({ length }, (_, i) => word[at(i)] ?? 0);
    }
}

/** What is believed at each moment, and whether the forecast for this moment is wrong. */
export const forecasts = (truth: readonly number[]) =>
  truth.map((v, t) => {
    const belief = believed(truth.slice(0, t), truth.length);
    return { belief, wrong: belief[t] !== v };
  });
