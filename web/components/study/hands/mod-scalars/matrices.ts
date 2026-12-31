// Square matrices with entries modulo 3, written row after row.
export type Matrix = number[];
const P = 3;
const upTo = (n: number) => Array.from({ length: n }, (_, i) => i);
export const side = (a: Matrix) => Math.round(Math.sqrt(a.length));
export const one = (n: number): Matrix => upTo(n * n).map((k) => (k % (n + 1) === 0 ? 1 : 0));
export const times = (a: Matrix, b: Matrix): Matrix => {
  const n = side(a);
  return upTo(n * n).map((k) => upTo(n).reduce((s, j) => s + a[n * Math.floor(k / n) + j] * b[n * j + (k % n)], 0) % P);
};
export const commute = (a: Matrix, b: Matrix) => times(a, b).join() === times(b, a).join();

/** Rows in reduced echelon form, without the zero rows. */
export function reduced(rows: number[][]): number[][] {
  const m = rows.map((r) => [...r]);
  let at = 0;
  for (let c = 0; m.length && c < m[0].length; c++) {
    const i = m.findIndex((r, k) => k >= at && r[c]);
    if (i < 0) continue;
    [m[at], m[i]] = [m[i], m[at]];
    const inv = m[at][c]; // 1 and 2 are their own inverses modulo 3
    m[at] = m[at].map((v) => (v * inv) % P);
    m.forEach((r, k) => {
      if (k !== at && r[c]) m[k] = r.map((v, j) => (v + (P - r[c]) * m[at][j]) % P);
    });
    at++;
  }
  return m.slice(0, at);
}

/** A basis of the matrices that commute with all the given ones. */
export function commuting(given: Matrix[], n: number): Matrix[] {
  // One equation for each entry of ab − ba, with the entries of b as unknowns.
  const unit = upTo(n * n).map((u) => upTo(n * n).map((k) => (k === u ? 1 : 0)));
  const eqs = given.flatMap((a) => {
    const cols = unit.map((b) => times(a, b).map((v, k) => (v + P - times(b, a)[k]) % P));
    return upTo(n * n).map((k) => cols.map((c) => c[k]));
  });
  const r = reduced(eqs);
  const lead = r.map((row) => row.findIndex(Boolean));
  return upTo(n * n)
    .filter((c) => !lead.includes(c))
    .map((c) => upTo(n * n).map((k) => (k === c ? 1 : lead.includes(k) ? (P - r[lead.indexOf(k)][c]) % P : 0)));
}

/** A basis of the smallest ring with 1 that contains the given matrices and the multiples of 1. */
export function made(given: Matrix[], n: number): Matrix[] {
  let basis = reduced([one(n)]);
  for (;;) {
    const more = reduced([...basis, ...basis.flatMap((b) => given.map((g) => times(b, g)))]);
    if (more.length === basis.length) return basis;
    basis = more;
  }
}

/** All combinations of a basis. */
export const span = (basis: Matrix[], n: number): Matrix[] =>
  basis.reduce<Matrix[]>((all, b) => all.flatMap((a) => upTo(P).map((c) => a.map((v, k) => (v + c * b[k]) % P))), [Array(n * n).fill(0)]);
