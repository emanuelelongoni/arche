// Recordings as lists of numbers, silent after their end, and rooms that answer one click with a list.
/** What the room with the answer k makes of the recording u. */
export const room = (k: number[], u: number[]) => Array.from({ length: k.length + u.length - 1 }, (_, n) => u.reduce((s, v, j) => s + v * (k[n - j] ?? 0), 0));
/** The parts of what is heard at the time n: the pairs (j, n - j) with a sound and an answer that are not 0. */
export const parts = (k: number[], u: number[], n: number) => u.flatMap((v, j) => (v && k[n - j] ? [{ j, age: n - j, u: v, k: k[n - j] }] : []));
/** An echo c times as strong is taken away. The errors of the recording alternate, which is the worst for c > 0: the error after m rounds, as a multiple of one error. */
export const grown = (c: number, m: number) => Array.from({ length: m + 1 }, (_, j) => c ** j).reduce((a, b) => a + b, 0);
