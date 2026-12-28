/* A matrix of whole numbers on its way to the diagonal form, one operation or one clearing at a time. */
export type Matrix = number[][];
export type Step = { m: Matrix; say: string; at: [number, number] | null };

const cp = (m: Matrix) => m.map((r) => [...r]);
const nth = ["first", "second", "third", "fourth"];
const many = (q: number) => (q === 1 ? "" : q === 2 ? " twice" : ` ${q} times`);
/** "Subtract the first row twice from the second row." with q of either sign. */
const line = (q: number, what: "row" | "column", from: number, to: number) => `${q > 0 ? "Subtract" : "Add"} the ${nth[from]} ${what}${many(Math.abs(q))} ${q > 0 ? "from" : "to"} the ${nth[to]} ${what}.`;

/** All steps from the matrix to the diagonal d₁ | d₂ | …. The first entry of the list is the matrix itself. */
export function steps(start: Matrix): Step[] {
  const m = cp(start);
  const [R, C] = [m.length, m[0].length];
  const out: Step[] = [{ m: cp(m), say: "Put in your own entries.", at: null }];
  const put = (say: string, at: [number, number]) => out.push({ m: cp(m), say, at });
  const row = (q: number, from: number, to: number) => (m[to] = m[to].map((v, j) => v - q * m[from][j]));
  const column = (q: number, from: number, to: number) => m.forEach((r) => (r[to] -= q * r[from]));
  for (let k = 0; k < Math.min(R, C); k++) {
    for (;;) {
      // The smallest entry of what is left goes to the corner.
      let best: [number, number] | null = null;
      for (let i = k; i < R; i++) for (let j = k; j < C; j++) if (m[i][j] && (!best || Math.abs(m[i][j]) < Math.abs(m[best[0]][best[1]]))) best = [i, j];
      if (!best) return finish(out, m);
      const [i, j] = best;
      if (i !== k) [m[i], m[k]] = [m[k], m[i]];
      if (j !== k) m.forEach((r) => ([r[j], r[k]] = [r[k], r[j]]));
      const neg = m[k][k] < 0;
      if (neg) m[k] = m[k].map((v) => (v ? -v : 0));
      const mu = m[k][k];
      if (i !== k || j !== k || neg) put(`Bring the smallest entry to the corner${neg ? " and make it positive" : ""}. It is ${mu}.`, [k, k]);
      const left = rest(m, k);
      if (left) {
        const [a, b] = left;
        if (b === k) {
          const q = Math.floor(m[a][k] / mu);
          const all = m[a][k] % mu === 0;
          row(q, k, a);
          put(line(q, "row", k, a) + (all ? "" : ` The remainder ${m[a][k]} is smaller than ${mu}.`), [a, k]);
        } else {
          const q = Math.floor(m[k][b] / mu);
          const all = m[k][b] % mu === 0;
          column(q, k, b);
          put(line(q, "column", k, b) + (all ? "" : ` The remainder ${m[k][b]} is smaller than ${mu}.`), [k, b]);
        }
        continue;
      }
      const odd = undivided(m, k);
      if (!odd) break;
      row(-1, odd[0], k);
      put(`${mu} does not divide ${out.at(-1)!.m[odd[0]][odd[1]]}. ${line(-1, "row", odd[0], k)}`, [k, odd[1]]);
    }
  }
  return finish(out, m);
}
/** An entry beside or below the corner k that is not 0. */
function rest(m: Matrix, k: number): [number, number] | null {
  for (let i = k + 1; i < m.length; i++) if (m[i][k]) return [i, k];
  for (let j = k + 1; j < m[0].length; j++) if (m[k][j]) return [k, j];
  return null;
}
function undivided(m: Matrix, k: number): [number, number] | null {
  for (let i = k + 1; i < m.length; i++) for (let j = k + 1; j < m[0].length; j++) if (m[i][j] % m[k][k]) return [i, j];
  return null;
}
const finish = (out: Step[], m: Matrix) => (out.push({ m: cp(m), say: "The matrix is diagonal, and each entry divides the next one.", at: null }), out);

/** The group with the columns as generators and the rows as relations: orders above 1, and the number of factors ℤ. */
export function group(m: Matrix) {
  const last = steps(m).at(-1)!.m;
  const d = last.map((r, i) => r[i] ?? 0).filter(Boolean);
  return { orders: d.filter((v) => v > 1), free: m[0].length - d.length };
}
