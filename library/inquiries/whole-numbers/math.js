// The mathematics of the pieces, without a page.
export const PHI = (1 + Math.sqrt(5)) / 2;
/** All solutions of x^n + c1 x^(n-1) + ... + cn = 0, as [re, im], the largest first. */
export const solutions = (c) => {
  const n = c.length, mul = ([a, b], [x, y]) => [a * x - b * y, a * y + b * x], div = ([a, b], [x, y]) => { const q = x * x + y * y; return [(a * x + b * y) / q, (b * x - a * y) / q]; };
  let z = Array.from({ length: n }, (_, k) => [1.3 * Math.cos(0.4 + (2 * Math.PI * k) / n), 1.3 * Math.sin(0.4 + (2 * Math.PI * k) / n)]);
  for (let t = 0; t < 300; t++) z = z.map((v, i) => { let f = [1, 0], g = [1, 0]; for (const a of c) { f = mul(f, v); f = [f[0] + a, f[1]]; } z.forEach((w, j) => { if (j !== i) g = mul(g, [v[0] - w[0], v[1] - w[1]]); }); const d = div(f, g); return [v[0] - d[0], v[1] - d[1]]; });
  return z.map(([a, b]) => [a, Math.abs(b) < 1e-9 ? 0 : b]).sort((u, v) => v[0] - u[0] || v[1] - u[1]);
};
/** The whole numbers s_0, ..., s_k: sums of the powers of all solutions (Newton's identities). */
export const sums = (c, k) => { const n = c.length, s = [n]; for (let j = 1; j <= k; j++) { let t = j <= n && c[j - 1] ? -j * c[j - 1] : 0; for (let i = 1; i <= n && i < j; i++) t -= c[i - 1] * s[j - i]; s.push(t || 0); } return s; };
export const tex = (c) => { const n = c.length, x = (k) => (k === 0 ? "" : k === 1 ? "x" : `x^${k}`), t = c.map((v, i) => -v).map((v, i) => (v ? `${v < 0 ? " - " : " + "}${Math.abs(v) === 1 && i < n - 1 ? "" : Math.abs(v)}${x(n - 1 - i)}` : "")).join(""); return `${x(n)} = ${t.startsWith(" + ") ? t.slice(3) : t.replace(" - ", "-")}`; };

// powers near whole numbers, with exact arithmetic
const ONE = 10n ** 60n;
const rootOf = (d) => { let x = BigInt(Math.floor(Math.sqrt(d) * 1e15)) * 10n ** 45n; for (let i = 0; i < 8; i++) x = (x + (BigInt(d) * ONE * ONE) / x) / 2n; return x; };
/** name, value as [a, b, d, q] for (a + b sqrt d)/q */
export const BASES = [["2 + \\sqrt3", [2, 1, 3, 1]], ["1 + \\sqrt2", [1, 1, 2, 1]], ["1 + \\sqrt3", [1, 1, 3, 1]], ["3 + \\sqrt3", [3, 1, 3, 1]], ["\\frac{1 + \\sqrt5}2", [1, 1, 5, 2]], ["\\frac{1 + \\sqrt3}2", [1, 1, 3, 2]], ["\\frac32", [3, 0, 2, 2]]];
/** The n-th power: the nearest whole number and the signed rest. */
export const power = ([a, b, d, q], n) => {
  let x = 1n, y = 0n; const [A, B, D] = [a, b, d].map(BigInt), r = rootOf(d); let Q = 1n;
  for (let i = 0; i < n; i++) [x, y, Q] = [A * x + B * D * y, A * y + B * x, Q * BigInt(q)];
  const v = (x * ONE + y * r) / Q, near = (v + ONE / 2n) / ONE; return { near, rest: Number(v - near * ONE) / Number(ONE) };
};
const small = (e) => (Math.abs(e) >= 0.001 ? Math.abs(e).toFixed(4) : `10^{${Math.floor(Math.log10(Math.abs(e)))}}`);
export const group = (n) => `${n}`.replace(/\B(?=(\d{3})+$)/g, "\\,");
export const powerSay = (i, n) => { const [name, v] = BASES[i], { near, rest } = power(v, n), p = `\\left(${name}\\right)^{${n}}`; return Math.abs(rest) >= 0.001 ? `$${p}$ is $${small(rest)}$ ${rest < 0 ? "below" : "above"} the whole number $${group(near)}$.` : `$${p}$ is less than $10^{${Math.floor(Math.log10(Math.abs(rest))) + 1}}$ ${rest < 0 ? "below" : "above"} the whole number $${group(near)}$.`; };

// companions in the disc
export const EQUATIONS = [[-4, 1], [-1, -1], [0, -1, -1], [-1, 0, -1], [-1, -1, -1], [-1, 0, 0, -1], [-1, -3], [0, -2, -2], [-1, -1, -1, 1]];
export const cpow = ([a, b], n) => { const r = Math.hypot(a, b) ** n, t = Math.atan2(b, a) * n; return [r * Math.cos(t), r * Math.sin(t)]; };
export const discSay = (i, n) => {
  const c = EQUATIONS[i], [big, ...rest] = solutions(c), s = sums(c, n)[n], far = rest.filter(([a, b]) => Math.hypot(a, b) > 1 + 1e-6).length, rim = rest.filter(([a, b]) => Math.abs(Math.hypot(a, b) - 1) < 1e-6).length, v = big[0] ** n;
  return `The largest solution is $${big[0].toFixed(4)}\\dots$ Its power with the exponent $${n}$ is $${v.toFixed(3)}$, and the sum of all is $${s}$. ${far ? `${far === 1 ? "One companion lies" : `${far} companions lie`} outside the circle.` : rim ? `${rim === 2 ? "Two" : rim} companions lie on the circle.` : rest.length === 1 ? "The companion lies inside the circle." : "All companions lie inside the circle."}`;
};

// the golden base: x = a + b phi with whole a, b
export const greedy = (N) => {
  let top = 0; while (PHI ** (top + 1) <= N + 1e-9) top++;
  const list = []; let a = N, b = 0;
  // at place k: does phi^k fit into a + b phi?
  const fib = (k) => { let [u, v] = [1, 0]; if (k >= 0) for (let i = 0; i < k; i++) [u, v] = [v, u + v]; else for (let i = 0; i > k; i--) [u, v] = [v - u, u]; return [u, v]; };
  const sign = (u, v) => { const t = 2 * u + v; if (t >= 0 && v >= 0) return u || v ? 1 : 0; if (t <= 0 && v <= 0) return -1; return t * t > 5 * v * v ? Math.sign(t) : Math.sign(v); };
  for (let k = top; k > -60; k--) { const [u, v] = fib(k); if (sign(a - u, b - v) >= 0) { list.push(k); a -= u; b -= v; } if (!a && !b) break; }
  return { list, done: !a && !b };
};
export const written = (N) => { const { list } = greedy(N), top = Math.max(0, list[0]), low = Math.min(0, list.at(-1)); let s = ""; for (let k = top; k >= low; k--) { s += list.includes(k) ? 1 : 0; if (k === 0 && low < 0) s += "."; } return s; };
export const goldenSay = (N) => { const { list } = greedy(N); return `$${N}$ is written $${written(N)}$. ${list.length === 1 ? "One bead is enough." : `The $${list.length}$ beads are worth $${N}$ together.`}`; };

// families: all irreducible equations with up to four solutions, all real, that fit into a room of length 4 between -2.5 and 2.5
export const FAMILIES = [[2],[1],[0],[-1],[-2],[-2,-1],[-1,-3],[-1,-1],[0,-3],[0,-2],[1,-3],[1,-1],[2,-1],[-2,-2,2],[-2,-1,1],[-1,-3,1],[-1,-2,1],[0,-4,-2],[0,-4,-1],[0,-4,1],[0,-4,2],[0,-3,-1],[0,-3,1],[1,-3,-1],[1,-2,-1],[2,-2,-2],[2,-1,-1],[-3,-1,7,-3],[-3,0,4,-1],[-2,-4,5,5],[-2,-3,4,1],[-2,-3,5,1],[-2,-2,3,1],[-1,-4,1,2],[-1,-4,2,3],[-1,-4,4,1],[-1,-3,1,1],[0,-5,-1,4],[0,-5,0,5],[0,-5,1,4],[0,-4,-1,1],[0,-4,0,1],[0,-4,0,2],[0,-4,1,1],[1,-4,-4,1],[1,-4,-2,3],[1,-4,-1,2],[1,-3,-1,1],[2,-4,-5,5],[2,-3,-5,1],[2,-3,-4,1],[2,-2,-3,1],[3,-1,-7,-3],[3,0,-4,-1]];
export const realRoots = (c) => solutions(c).map((z) => z[0]).sort((a, b) => a - b);
const MEMBERS = FAMILIES.map((c) => realRoots(c));
export const inRoom = (left, length) => MEMBERS.filter((r) => r[0] >= left - 1e-9 && r.at(-1) <= left + length + 1e-9).sort((a, b) => a.length - b.length || a[0] - b[0]);
export const show = (x) => `${Math.round(x * 10) / 10}`;
export const roomSay = (left, length) => { const f = inRoom(left, length), n = [1, 2, 3, 4].map((k) => f.filter((r) => r.length === k).length); return `Between $${show(left)}$ and $${show(left + length)}$ lie ${f.length === 1 ? "only one family" : `$${f.length}$ families`} with at most four members: $${n[0]}$ with one, $${n[1]}$ with two, $${n[2]}$ with three, $${n[3]}$ with four.`; };

// parts after the point
export const ROWS = 40;
export const part = (i, n) => { const { rest } = power(BASES[i][1], n); return rest < 0 ? 1 + rest : rest; };
export const HALVES = [6, 0, 4, 2, 3];
export const halvesSay = (i) => { const p = Array.from({ length: ROWS }, (_, n) => part(i, n + 1)), d = p.map((v) => Math.min(v, 1 - v)), last = Math.max(...d.slice(-10)); return `The first $${ROWS}$ powers of $${BASES[i][0]}$. Among the last ten the largest distance from a whole number is ${last < 0.001 ? "less than $0.001$" : `$${last.toFixed(3)}$`}.`; };
/** Mahler's game: the numbers until two odd ones are neighbours. */
export const game = (m) => { const l = [m]; while (l.length < 10000) { const x = l.at(-1), y = x % 2n ? (3n * x + 1n) / 2n : (3n * x) / 2n; l.push(y); if (x % 2n && y % 2n) break; } return l; };
