// The mathematics of the pieces, without a page.
export const mod = (a, n) => ((a % n) + n) % n;
export const power = (t, k, n) => { let r = 1 % n; while (k--) r = (r * t) % n; return r; };
export const factors = (n) => { const f = []; for (let p = 2; n > 1; p++) while (n % p === 0) f.push(p), (n /= p); return f; };

/** A mattress as [side up, end at the head]; a seat as the number of quarter turns. */
export const things = {
  mattress: { start: 0, moves: [["Roll it over the long side", 2], ["Tip it over the short side", 3], ["Turn it flat by half a turn", 1]], go: (x, m) => x ^ m },
  seat: { start: 0, moves: [["A quarter turn", 1], ["Half a turn", 2], ["Three quarter turns", 3]], go: (x, m) => (x + m) % 4 },
};

/** Why n has more than one kind, or null if it has only one. */
export function spoil(n) {
  const f = factors(n), ps = [...new Set(f)];
  const p = ps.find((x) => n % (x * x) === 0);
  if (p) return { square: p };
  for (const a of ps) for (const b of ps) if ((b - 1) % a === 0) return { small: a, large: b };
  return null;
}

/** The table of the pairs (k, i) for aᵏbⁱ with bab⁻¹ = aᵗ and b² = aᶜ; element k + m·i. */
export const half = (m, t, c) => Array.from({ length: 2 * m }, (_, x) => Array.from({ length: 2 * m }, (_, y) => {
  const k = x % m, i = x < m ? 0 : 1, l = y % m, j = y < m ? 0 : 1;
  return mod(k + (i ? t : 1) * l + (i && j ? c : 0), m) + m * ((i + j) % 2);
}));
export const halfWorks = (m, t, c) => (t * t) % m === 1 % m && (t * c) % m === c % m;

/** The product of (v, w) and (v', w'), both as bits: r switches, `rule(i, j)` the lamps for i pressed while j is up, i ≤ j. */
export const carry = (r, rule) => (v, u) => {
  let w = 0;
  for (let i = 0; i < r; i++) if ((u >> i) & 1) for (let j = i; j < r; j++) if ((v >> j) & 1) w ^= rule(i, j);
  return w;
};
export const lamps = (r, s, rule) => {
  const c = carry(r, rule), n = 2 ** (r + s), R = 2 ** r;
  return Array.from({ length: n }, (_, x) => Array.from({ length: n }, (_, y) => ((x % R) ^ (y % R)) + R * ((x >> r) ^ (y >> r) ^ c(x % R, y % R))));
};

export const isGroup = (T) => {
  const n = T.length, all = (row) => new Set(row).size === n;
  if (!T.every(all) || !T.every((_, y) => all(T.map((row) => row[y])))) return false;
  for (let x = 0; x < n; x++) for (let y = 0; y < n; y++) for (let z = 0; z < n; z++) if (T[T[x][y]][z] !== T[x][T[y][z]]) return false;
  return true;
};
export const one = (T) => T.findIndex((row, x) => row[x] === x);
export const orders = (T) => { const e = one(T); return T.map((_, x) => { let k = 1, y = x; while (y !== e) (y = T[y][x]), k++; return k; }); };
/** How many elements of each order, as a word such as "1 2 2 4 4 4 4 8". */
export const profile = (T) => orders(T).sort((a, b) => a - b).join(" ");
export const commutes = (T) => T.every((row, x) => row.every((z, y) => z === T[y][x]));
export const KINDS = {
  "1 2 4 4 8 8 8 8": "$Z_8$", "1 2 2 2 4 4 4 4": "$Z_4 \\times Z_2$", "1 2 2 2 2 2 2 2": "$Z_2 \\times Z_2 \\times Z_2$", "1 2 2 2 2 2 4 4": "$D_4$", "1 2 4 4 4 4 4 4": "$Q_8$",
  "1 2 3 3 4 4 6 6 12 12 12 12": "$Z_{12}$", "1 2 2 2 3 3 6 6 6 6 6 6": "$Z_6 \\times Z_2$", "1 2 2 2 2 2 2 2 3 3 6 6": "$D_6$", "1 2 3 3 4 4 4 4 4 4 6 6": "$Q_{12}$", "1 2 2 2 3 3 3 3 3 3 3 3": "the tetrahedron",
};
export const EIGHT = [half(8, 1, 0).slice(0, 8).map((r) => r.slice(0, 8)), half(4, 1, 0), lamps(3, 0, () => 0), half(4, 3, 0), half(4, 3, 2)];
/** The same table with other names: the element x gets the name p[x]. */
export const rename = (T, p) => { const N = T.map((r) => r.slice()); T.forEach((row, x) => row.forEach((z, y) => (N[p[x]][p[y]] = p[z]))); return N; };

/** How often each distance occurs between the chosen members of a club on a circle with q places. */
export const distances = (club, q) => { const d = Array(q).fill(0); for (const x of club) for (const y of club) if (x !== y) d[mod(y - x, q)]++; return d.slice(1); };

const names = (k) => { let r = 1n; for (let i = 0; i < k; i++) r *= 2n ** BigInt(k) - 2n ** BigInt(i); return r; };
/** Full rules and names for r switches and s lamps. */
export function count(r, s) {
  const d = (r * (r + 1)) / 2;
  let full = 1n;
  for (let i = 0; i < s; i++) full *= 2n ** BigInt(d) - 2n ** BigInt(i);
  if (s > d) full = 0n;
  const called = names(r) * names(s);
  return { all: 2n ** BigInt(s * d), full, called, least: (full + called - 1n) / called };
}
export const known = { 3: 5, 4: 14, 5: 51, 6: 267, 7: 2328, 8: 56092, 9: 10494213, 10: 49487367289 };
