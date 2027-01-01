export const bits = (n: number) => n.toString(2);
/** Adding in columns: the carries that arise, as a word written above the columns, and the result. */
export function add(a: string, b: string) {
  const w = Math.max(a.length, b.length) + 1;
  const [p, q] = [a.padStart(w, "0"), b.padStart(w, "0")];
  let c = 0, out = "", up = "";
  let carries = 0;
  for (let i = w - 1; i >= 0; i--) {
    const s = +p[i] + +q[i] + c;
    up = (c ? "1" : " ") + up;
    out = (s % 2) + out;
    c = s > 1 ? 1 : 0;
    carries += c;
  }
  return { up, sum: out.replace(/^0+(?=.)/, ""), carries };
}

/** The operation m on 0, 1, 2, carried along the dictionary f: m'(f a, f b) = f (m (a, b)). */
export function carried(m: number[][], f: number[]) {
  const o = [0, 1, 2].map(() => [0, 0, 0]);
  for (const a of [0, 1, 2]) for (const b of [0, 1, 2]) o[f[a]][f[b]] = f[m[a][b]];
  return o;
}
export const DICTIONARIES = [[0, 1, 2], [1, 0, 2], [0, 2, 1], [2, 1, 0], [1, 2, 0], [2, 0, 1]];
