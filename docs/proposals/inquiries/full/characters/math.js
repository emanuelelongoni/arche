// The mathematics of the pieces, without a page.

/* Four cards. A move is a list p: the thing at place i goes to place p[i]. */
export const all = (n) => (n ? all(n - 1).flatMap((p) => Array.from({ length: n }, (_, i) => [...p.slice(0, i), n - 1, ...p.slice(i)])) : [[]]);
export const after = (a, b) => b.map((x) => a[x]); // first b, then a
export const undo = (a) => a.reduce((r, x, i) => ((r[x] = i), r), []);
export const swap = (i, j, n = 4) => Array.from({ length: n }, (_, k) => (k === i ? j : k === j ? i : k));
export const circles = (p) => {
  const seen = new Set(), out = [];
  p.forEach((_, i) => {
    if (seen.has(i)) return;
    const c = [];
    for (let j = i; !seen.has(j); j = p[j]) seen.add(j), c.push(j);
    out.push(c);
  });
  return out;
};
export const kinds = ["all in place", "one exchange", "two exchanges", "circle of three", "circle of four"];
export const sizes = [1, 6, 3, 8, 6];
const shape = { 1111: 0, 112: 1, 22: 2, 13: 3, 4: 4 };
export const kind = (p) => shape[circles(p).map((c) => c.length).sort().join("")];
export const inPlace = (p) => p.filter((x, i) => x === i).length;

/** steps[i][j]: how many of the six exchanges lead from an order of the kind i to one of the kind j. */
export const steps = [[0, 6, 0, 0, 0], [1, 0, 1, 4, 0], [0, 2, 0, 0, 4], [0, 3, 0, 0, 3], [0, 0, 2, 4, 0]];
export const oneMore = (ways) => ways.map((_, j) => ways.reduce((s, w, i) => s + w * BigInt(steps[i][j]), 0n));

/* The table of the moves of four cards. */
export const names = ["I", "II", "III", "IV", "V"];
export const rows = [[1, 1, 1, 1, 1], [1, -1, 1, 1, -1], [2, 0, 2, -1, 0], [3, 1, -1, 0, -1], [3, -1, -1, 0, 1]];
/** The sum over all 24 moves of the product of two lists. */
export const pair = (a, b) => a.reduce((s, x, i) => s + sizes[i] * x * b[i], 0);
/** The number by which the sum of all moves of a kind multiplies the simple space of a row. */
export const number = (row, k) => (sizes[k] * rows[row][k]) / rows[row][0];
export const waysBack = (k, n) => rows.reduce((s, r, i) => s + BigInt(r[0] ** 2) * BigInt(number(i, k)) ** BigInt(n), 0n) / 24n;
export const seen = [["the faces", [6, 0, 2, 0, 2]], ["the corners", [8, 0, 0, 2, 0]], ["the edges", [12, 2, 0, 0, 0]], ["its 24 turns", [24, 0, 0, 0, 0]]];

/* A move of four cards as a matrix, in the old axes and in the new ones. */
export const axes = [[1, 1, 1, 1], [1, 1, -1, -1], [1, -1, 1, -1], [1, -1, -1, 1]];
export const matrix = (p) => p.map((_, r) => p.map((x) => +(x === r)));
export const turned = (p) => axes.map((r) => axes.map((c) => c.reduce((s, x, i) => s + x * r[p[i]], 0) / 4));
export const trace = (m) => m.reduce((s, r, i) => s + r[i], 0);

/* The die. The faces 0 and 1, 2 and 3, 4 and 5 are opposite. */
export const blur = (x) => x.map((_, i) => x.reduce((s, y, j) => s + (i >> 1 === j >> 1 ? 0 : y), 0) / 4);
/** What the die says after n steps. */
export const dieSays = (x, n) => {
  const same = (a, b) => Math.abs(a - b) < 1e-9, mean = x.reduce((a, b) => a + b) / 6, far = Math.max(...x.map((y) => Math.abs(y - mean)));
  const at = n === 0 ? "At the beginning." : `After ${n} ${n === 1 ? "step" : "steps"}.`;
  if (far < 1e-9) return `${at} All six numbers are equal.`;
  const pairs = [0, 2, 4].every((i) => same(x[i], x[i + 1]));
  return `${at} ${pairs ? "Opposite faces have the same number." : "Not all opposite faces have the same number."} The farthest from the average is ${far < 0.0005 ? "less than 0.001" : far.toFixed(3)} away from it.`;
};

/* Two groups with eight members: pairs [sort, sign], where sign 1 means "times z". */
export const eight = {
  square: { title: "the square", names: ["1", "half turn", "quarter turns", "two mirrors", "two mirrors"], back: [0, 0, 1, 0, 0] },
  quaternions: { title: "the quaternions", names: ["1", "−1", "i, −i", "j, −j", "k, −k"], back: [0, 0, 1, 1, 1] },
};
export const eightSizes = [1, 1, 2, 2, 2], lastRow = [2, -2, 0, 0, 0];
export const squareAverage = (g) => eight[g].back.reduce((s, b, i) => s + eightSizes[i] * lastRow[b], 0) / 8;

/* Methane: springs between carbon and each hydrogen, and between each two hydrogens. */
export const atoms = [[0, 0, 0], [1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]];
/** Eigenvalues and eigenvectors of a symmetric matrix, by Jacobi's rotations. */
export const eigen = (M) => {
  const n = M.length, A = M.map((r) => [...r]), V = M.map((_, i) => M.map((_, j) => +(i === j)));
  for (let round = 0; round < 60; round++) {
    let off = 0;
    for (let p = 0; p < n; p++)
      for (let q = p + 1; q < n; q++) {
        off += A[p][q] ** 2;
        if (Math.abs(A[p][q]) < 1e-15) continue;
        const h = (A[q][q] - A[p][p]) / (2 * A[p][q]), t = (h < 0 ? -1 : 1) / (Math.abs(h) + Math.hypot(h, 1)), c = 1 / Math.hypot(t, 1), s = t * c;
        const turn = (B) => { for (let k = 0; k < n; k++) { const a = B[k][p], b = B[k][q]; (B[k][p] = c * a - s * b), (B[k][q] = s * a + c * b); } };
        turn(A), turn(V);
        for (let k = 0; k < n; k++) { const a = A[p][k], b = A[q][k]; (A[p][k] = c * a - s * b), (A[q][k] = s * a + c * b); }
      }
    if (off < 1e-26) break;
  }
  return A.map((r, i) => ({ value: r[i], vector: V.map((v) => v[i]) })).sort((a, b) => a.value - b.value);
};
/** The pitches: [{ pitch, motions: [displacements of the five atoms] }], the six free directions left out. */
export const pitches = (toCarbon, between, heavy = 0) => {
  const mass = [12, ...[0, 1, 2, 3].map((i) => (i < heavy ? 2 : 1))], K = Array.from({ length: 15 }, () => Array(15).fill(0));
  for (let a = 0; a < 5; a++)
    for (let b = a + 1; b < 5; b++) {
      const d = atoms[b].map((x, i) => x - atoms[a][i]), l = Math.hypot(...d), k = (a ? between : toCarbon) / l ** 2;
      for (let i = 0; i < 3; i++)
        for (let j = 0; j < 3; j++) {
          const v = k * d[i] * d[j];
          (K[3 * a + i][3 * a + j] += v), (K[3 * b + i][3 * b + j] += v), (K[3 * a + i][3 * b + j] -= v), (K[3 * b + i][3 * a + j] -= v);
        }
    }
  const w = (i) => Math.sqrt(mass[Math.floor(i / 3)]), out = [];
  for (const { value, vector } of eigen(K.map((r, i) => r.map((v, j) => v / w(i) / w(j)))).slice(6)) {
    const pitch = Math.sqrt(value), u = vector.map((x, i) => x / w(i)), top = Math.max(...[0, 1, 2, 3, 4].map((a) => Math.hypot(...u.slice(3 * a, 3 * a + 3))));
    const motion = atoms.map((_, a) => u.slice(3 * a, 3 * a + 3).map((x) => x / top)), last = out.at(-1);
    if (last && Math.abs(last.pitch - pitch) < 1e-7) last.motions.push(motion);
    else out.push({ pitch, motions: [motion] });
  }
  return out;
};
