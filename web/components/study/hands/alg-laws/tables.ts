// A product on 0, 1, 2 as a table t[x][y].
export type Table = number[][];
const O = [0, 1, 2];
export const LAWS: { name: string; two: (t: Table, x: number, y: number, z: number) => [number, number]; says: [string, string]; letters: number }[] = [
  { name: "xy ≈ yx", says: ["xy", "yx"], letters: 2, two: (t, x, y) => [t[x][y], t[y][x]] },
  { name: "xx ≈ x", says: ["xx", "x"], letters: 1, two: (t, x) => [t[x][x], x] },
  { name: "(xy)z ≈ x(yz)", says: ["(xy)z", "x(yz)"], letters: 3, two: (t, x, y, z) => [t[t[x][y]][z], t[x][t[y][z]]] },
  { name: "x(xy) ≈ xy", says: ["x(xy)", "xy"], letters: 2, two: (t, x, y) => [t[x][t[x][y]], t[x][y]] },
  { name: "(xy)y ≈ x", says: ["(xy)y", "x"], letters: 2, two: (t, x, y) => [t[t[x][y]][y], x] },
];
/** The first values at which a law fails, or null if it holds. */
export function fails(t: Table, k: number) {
  const law = LAWS[k];
  for (const x of O) for (const y of law.letters > 1 ? O : [0]) for (const z of law.letters > 2 ? O : [0]) {
    const [l, r] = law.two(t, x, y, z);
    if (l !== r) return { at: [x, y, z].slice(0, law.letters), l, r };
  }
  return null;
}

/** One diagonal after the other: two numbers in one parcel, and back. */
export const pack = (x: number, y: number) => ((x + y) * (x + y + 1)) / 2 + y;
export function unpack(k: number): [number, number] {
  let s = 0;
  while (((s + 1) * (s + 2)) / 2 <= k) s++;
  const y = k - (s * (s + 1)) / 2;
  return [s - y, y];
}

/** A wish for three switches: w[i] says whether the lamp burns, with i = 4x + 2y + z. */
export type Wish = boolean[];
const EIGHT = [0, 1, 2, 3, 4, 5, 6, 7];
const within = (u: number, v: number) => (u & v) === u;
/** A position and one with one more switch on, at which the lamp goes out, or null. */
export function drop(w: Wish) {
  for (const u of EIGHT) for (const b of [4, 2, 1]) if (!(u & b) && w[u] && !w[u | b]) return [u, u | b];
  return null;
}
/** The positions at which the lamp burns and below which it does not. */
export const least = (w: Wish) => EIGHT.filter((u) => w[u] && !EIGHT.some((v) => v !== u && w[v] && within(v, u)));
