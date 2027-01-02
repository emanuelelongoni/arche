// The mathematics behind the pieces.
export const mod = (a, n) => ((a % n) + n) % n;
export const gcd = (a, b) => (b ? gcd(b, a % b) : a);
export const lcm = (a, b) => (a / gcd(a, b)) * b;
export const prime = (n) => { if (n < 2) return false; for (let d = 2; d * d <= n; d++) if (n % d === 0) return false; return true; };
export const power = (a, k, n) => { let r = 1n, b = BigInt(a) % BigInt(n); for (let e = BigInt(k), N = BigInt(n); e; e >>= 1n) { if (e & 1n) r = (r * b) % N; b = (b * b) % N; } return Number(r); };
export const order = (a, n) => { let k = 1; for (let x = mod(a, n); x !== 1; x = (x * a) % n) k++; return k; };

// ---- the rings of the remainders under multiplying by 10
export const rings = (n) => {
  const seen = new Set(), out = [];
  for (let m = 1; m < n; m++) if (gcd(m, n) === 1 && !seen.has(m)) { const r = []; for (let x = m; !seen.has(x); x = (10 * x) % n) seen.add(x), r.push(x); out.push(r); }
  return out;
};
export const digits = (m, n) => { const out = []; let x = m; do { out.push(Math.floor((10 * x) / n)); x = (10 * x) % n; } while (x !== m); return out.join(""); };

// ---- candidates 2kp + 1 for a factor of 2^p - 1
export const candidate = (p, k) => { const q = 2 * k * p + 1; return { q, prime: prime(q), rest: power(2, p, q) }; };
export const root = (p) => Math.floor(Math.sqrt(2 ** p - 1)); // exact enough for p up to 43, tested

// ---- Lucas and Lehmer
export const list = (p) => { const M = 2n ** BigInt(p) - 1n, out = [4n]; for (let k = 2; k < p; k++) out.push((out.at(-1) ** 2n - 2n + M) % M); return out; };

// ---- the cat: a picture is a list of N * N entries, row by row from the top
export const step = (pic, N) => { const out = new Uint8Array(N * N); for (let y = 0; y < N; y++) for (let x = 0; x < N; x++) out[((x + y) % N) * N + ((2 * x + y) % N)] = pic[y * N + x]; return out; };
export const period = (N) => { let [a, b, c, d] = [2, 1, 1, 1].map((x) => x % N), k = 1; while (a !== 1 % N || b || c || d !== 1 % N) { [a, b, c, d] = [(2 * a + c) % N, (2 * b + d) % N, (a + c) % N, (b + d) % N]; k++; } return k; };
// A figure that shows which way is up: the letter F.
export const drawing = (N) => { const out = new Uint8Array(N * N); for (let y = 0; y < N; y++) for (let x = 0; x < N; x++) { const u = (x + 0.5) / N, v = (y + 0.5) / N; out[y * N + x] = v > 0.12 && v < 0.88 && u > 0.25 && u < 0.78 && (u < 0.42 || v < 0.27 || (v > 0.42 && v < 0.56 && u < 0.66)) ? 1 : 0; } return out; };

// ---- three orders: tables [a, b, c, d] modulo p, a table and its negative counted as one
export const mul = (A, B, p) => [A[0] * B[0] + A[1] * B[2], A[0] * B[1] + A[1] * B[3], A[2] * B[0] + A[3] * B[2], A[2] * B[1] + A[3] * B[3]].map((x) => mod(x, p));
const one = (A, p) => !A[1] && !A[2] && A[0] === A[3] && (A[0] === 1 || A[0] === p - 1);
export const size = (A, p) => { let k = 1; for (let B = A; !one(B, p); B = mul(B, A, p)) k++; return k; };
export const triple = (k, m, n) => {
  const N = 2 * lcm(lcm(k, m), n);
  let p = N + 1;
  while (!prime(p)) p += N;
  const of = (d) => { for (let x = 2; x < p; x++) if (order(x, p) === d) return x; }, inv = (x) => power(x, p - 2, p), [u, v, w] = [of(2 * k), of(2 * m), of(2 * n)];
  const t = mod(w + inv(w) - u * v - inv(u) * inv(v), p), a = [u, 1, 0, inv(u)], b = [v, 0, t, inv(v)];
  return { p, a, b, ab: mul(a, b, p) };
};

// ---- the four switches on rows of zeros and ones
export const flip = (s, r) => {
  const out = [...r];
  if (s === "a") return (out[0] = 1 - out[0]), out;
  const ones = r.indexOf(0);
  if (ones < 0 || ones + 1 >= r.length || ones % 3 === { d: 0, c: 1, b: 2 }[s]) return out;
  out[ones + 1] = 1 - out[ones + 1];
  return out;
};
export const run = (w, r) => [...w].reduceRight((x, s) => flip(s, x), r); // read from the right
export const back = (w, L = 10) => { // after how many rounds all rows of L digits are back
  const n = 1 << L, row = (i) => Array.from({ length: L }, (_, k) => (i >> k) & 1), num = (r) => r.reduce((s, x, k) => s + (x << k), 0), f = Array.from({ length: n }, (_, i) => num(run(w, row(i))));
  let all = 1;
  const seen = Array(n).fill(false);
  for (let i = 0; i < n; i++) if (!seen[i]) { let k = 0; for (let x = i; !seen[x]; x = f[x]) (seen[x] = true), k++; all = lcm(all, k); }
  return all;
};

// ---- rules that make the next number from the last one and the one before
export const RULES = {
  six: ["last minus the one before", (x, y) => y - x], three: ["minus both", (x, y) => -y - x], four: ["minus the one before", (x, y) => -x],
  two: ["twice the last minus the one before", (x, y) => 2 * y - x], golden: ["both together", (x, y) => x + y], nine: ["size of the last minus the one before", (x, y) => Math.abs(y) - x],
};
export const row = (key, x, y, n) => { const out = [x, y]; while (out.length < n) out.push(RULES[key][1](out.at(-2), out.at(-1))); return out; };
