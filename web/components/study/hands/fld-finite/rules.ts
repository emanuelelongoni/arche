/** A rule modulo 2: the next term is the sum of the terms that lie `back` places before it. The largest one is always used. */
export const run = (back: number[]) => {
  const n = Math.max(...back);
  const u: number[] = Array.from({ length: n }, (_, i) => (i === n - 1 ? 1 : 0));
  const first = u.join("");
  do u.push(back.reduce((s, b) => s + u[u.length - b], 0) % 2);
  while (u.slice(-n).join("") !== first);
  return u.slice(0, -n);
};

/** The polynomial X^n − Σ X^(n−b) as bits, and its factors modulo 2 by trial division. */
export const polynomialOf = (back: number[]) => {
  const n = Math.max(...back);
  return back.reduce((s, b) => s | (1 << (n - b)), 1 << n);
};
const degree = (f: number) => 31 - Math.clz32(f);
const divide = (f: number, g: number): [number, number] => {
  let q = 0;
  while (f && degree(f) >= degree(g)) {
    const s = degree(f) - degree(g);
    q |= 1 << s;
    f ^= g << s;
  }
  return [q, f];
};
export const factorsOf = (f: number) => {
  const out: number[] = [];
  for (let g = 2; degree(g) * 2 <= degree(f); ) {
    const [q, r] = divide(f, g);
    if (r) g++;
    else {
      out.push(g);
      f = q;
    }
  }
  return [...out, f];
};
export const bits = (f: number) => Array.from({ length: degree(f) + 1 }, (_, i) => (f >> i) & 1);
