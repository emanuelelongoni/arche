// The arithmetic behind the pieces, and the sentences that they say.
export const mod = (a, m) => ((a % m) + m) % m;
export const powmod = (a, e, m) => {
  let r = 1n, b = mod(BigInt(a), BigInt(m));
  for (let n = BigInt(e), M = BigInt(m); n > 0n; n >>= 1n, b = (b * b) % M) if (n & 1n) r = (r * b) % M;
  return Number(r % BigInt(m));
};
export const primes = (n) => {
  const out = [];
  for (let k = 2; k <= n; k++) if (out.every((p) => k % p)) out.push(k);
  return out;
};

/** The square next to v ≥ 0: its root, and how far it is from v (positive if the square is larger). */
export const nextSquare = (v) => {
  let r = Math.floor(Math.sqrt(v));
  while (r * r > v) r--;
  while ((r + 1) * (r + 1) <= v) r++;
  return v - r * r <= (r + 1) ** 2 - v ? [r, r * r - v] : [r + 1, (r + 1) ** 2 - v];
};
export const least = (k) => {
  let x = 0;
  while (x ** 3 + k >= 0) x--;
  while (x ** 3 + k < 0) x++;
  return x;
};
export const sign = (n) => (n < 0 ? `-${-n}` : `${n}`);
const plus = (k) => (k < 0 ? `- ${-k}` : `+ ${k}`);
/** So far every number of the pieces is exact: |x| in the hunt, and n in n² + a. */
export const LIMIT = 100000;
export const huntWords = (k, x) => {
  const v = x ** 3 + k;
  if (v < 0) return `$${sign(x)}^3 ${plus(k)} = ${sign(v)}$ is negative.`;
  const [r, d] = nextSquare(v);
  return `$${x < 0 ? `(${x})` : x}^3 ${plus(k)} = ${v}$. ${d === 0 ? `That is $${r}^2$. A hit!` : `The nearest square is $${r}^2 = ${r * r}$, and $${Math.abs(d)}$ ${d > 0 ? "larger" : "smaller"}.`}`;
};

/** All sums of s n-th powers on the clock m. */
export const sums = (n, s, m) => {
  const P = new Set(Array.from({ length: m }, (_, x) => powmod(x, n, m)));
  let S = new Set([0]);
  for (let i = 0; i < s; i++) S = new Set([...S].flatMap((a) => [...P].map((b) => (a + b) % m)));
  return S;
};
export const names = { 2: ["square", "squares"], 3: ["cube", "cubes"], 4: ["fourth power", "fourth powers"], 5: ["fifth power", "fifth powers"], 6: ["sixth power", "sixth powers"] };
export const many = (s, n) => (s === 1 ? `a single ${names[n][0]}` : `${s} ${names[n][1]}`);
export const clockWords = (n, s, m) => {
  const S = sums(n, s, m), r = 2028 % m, count = `${many(s, n)} ${s === 1 ? "reaches" : "reach"} ${S.size === m ? "every place" : `${S.size} of the ${m} places`}`;
  return `${count[0].toUpperCase()}${count.slice(1)}. The place of $2028$ is $${r}$. ${S.has(r) ? "It is filled, so this clock does not forbid it." : `It is empty. So $2028$ is not the sum of ${s === 1 ? "a single" : s} ${names[n][s === 1 ? 0 : 1]}.`}`.replace("is not the sum of a single", "is not a");
};

/** The book number. */
export const good = [0, 3, 0, 6, 4, 0, 6, 1, 5, 2];
export const check = (d) => d.reduce((s, x, i) => s + (10 - i) * x, 0);
export const digit = (x) => (x === 10 ? "X" : `${x}`);
export const bookWords = (d) => {
  const s = check(d), same = d.every((x, i) => x === good[i]);
  return `The sum is $${s} = 11 \\cdot ${Math.floor(s / 11)}${s % 11 ? ` + ${s % 11}` : ""}$. ${s % 11 ? "The clock notices that something is wrong." : same ? "This number is in order." : "The clock notices nothing, although this is not the number we began with."}`;
};

/** From y on the clock p^e to the clock p^(e+1), for the square a. The candidates and what is left of each. */
export const step = (a, p, e, y) => {
  const q = p ** e, Q = q * p;
  return Array.from({ length: p }, (_, t) => ({ t, y: y + q * t, rest: mod(a - (y + q * t) ** 2, Q) / q }));
};
export const stepWords = (a, p, e, c) => `On the clock $${p ** (e + 1)}$ the difference $${a} - ${c.y}^2$ is $${c.rest * p ** e}$, not $0$.`;
export const start = (a, p) => Array.from({ length: p }, (_, y) => y).find((y) => y && mod(a - y * y, p) === 0);

/** Pairs on the clock p with y² = x³ + k. */
export const points = (p, k) => {
  const out = [];
  for (let x = 0; x < p; x++) for (let y = 0; y < p; y++) if (mod(y * y - x ** 3 - k, p) === 0) out.push([x, y]);
  return out;
};
export const binom = (n, k) => {
  let r = 1n;
  for (let i = 1n; i <= BigInt(k); i++) r = (r * (BigInt(n) - i + 1n)) / i;
  return r;
};
/** All hits and near misses (3 or less) from x = from to x = to. */
export const close = (k, from, to) => {
  const hits = [], near = [];
  for (let x = Math.max(from, least(k)); x <= to; x++) {
    const [, d] = nextSquare(x ** 3 + k);
    if (d === 0) hits.push(x);
    else if (Math.abs(d) <= 3) near.push(x);
  }
  return { hits, near };
};
export const closeWords = (seen, hits, near) => `Up to $x = ${seen}$. ${hits.length ? `Hits: $${hits.map(sign).join(", ")}$.` : "No hit."}${near.length ? ` Misses by $3$ or less: $${near.map(sign).join(", ")}$.` : ""}`;

/** For a list of points on the clock p: how many choices of j points have the sum (0,0), for all j. */
export const choices = (P, p) => {
  let T = new Map([["0,0,0", 1]]);
  for (const [a, b] of P) {
    const U = new Map(T);
    for (const [key, c] of T) {
      const [n, u, v] = key.split(",").map(Number), to = [n + 1, (u + a) % p, (v + b) % p].join();
      U.set(to, (U.get(to) ?? 0) + c);
    }
    T = U;
  }
  return Array.from({ length: P.length + 1 }, (_, j) => T.get(`${j},0,0`) ?? 0);
};
export const tallyWords = (P) => {
  if (P.length < 9) return `${P.length} of nine points.`;
  const c = choices(P, 3), a = 1 - c[3] + c[6] - c[9], b = c[2] - c[5] + c[8], d = 3 - 2 * c[2] - 2 * c[3] + c[5] + c[6];
  return `$1 - [3] + [6] - [9] = ${a}$, $[2] - [5] + [8] = ${b}$, $3 - 2[2] - 2[3] + [5] + [6] = ${d}$. All three are multiples of $3$.`;
};
export const countWords = (n) => `There ${n === 1 ? "is $1$ solution" : `are $${n}$ solutions`}.`;

export const factors = (n) => {
  const out = [];
  for (let p = 2; p * p <= n; p++) while (n % p === 0) out.push(p), (n /= p);
  return n > 1 ? [...out, n] : out;
};

/** Three of the given places whose centre has whole coordinates, or null. */
export const three = (P) => {
  for (let i = 0; i < P.length; i++) for (let j = i + 1; j < P.length; j++) for (let l = j + 1; l < P.length; l++) if ([0, 1].every((c) => (P[i][c] + P[j][c] + P[l][c]) % 3 === 0)) return [i, j, l];
  return null;
};
export const planeWords = (P) => {
  const t = three(P), n = P.length, pts = `${n} ${n === 1 ? "point" : "points"}`;
  if (!n) return "The board is empty.";
  if (t) return `${pts}, and three of them have a whole centre.`;
  return n < 3 ? `${pts}.` : `${pts}, and no three of them have a whole centre.${n === 8 ? " Now add one more." : ""}`;
};

export const mersenne = 2n ** 67n - 1n;
export const cole = [193707721n, 761838257287n];
export const coleClock = (p) => {
  const P = BigInt(p), a = Number(cole[0] % P), b = Number(cole[1] % P);
  return { a, b, right: (a * b) % p, left: Number(mersenne % P) };
};
export const coleWords = (n) => {
  const ps = primes(59).slice(0, n);
  if (!n) return "No clock has been asked yet.";
  const p = ps[n - 1], { a, b, left, right } = coleClock(p), prod = ps.reduce((s, q) => s * BigInt(q), 1n);
  return `On the clock $${p}$ the factors are $${a}$ and $${b}$, and $${a} \\cdot ${b}$ leaves $${right}$. The number $2^{67} - 1$ leaves $${left}$. The clocks so far multiply to a number with ${String(prod).length} ${String(prod).length === 1 ? "digit" : "digits"}.${prod > mersenne ? " That is more than either number. They are equal." : ""}`;
};
