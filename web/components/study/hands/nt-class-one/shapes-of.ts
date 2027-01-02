/**
 * The shapes of the ideals in the ring of integers of Q(sqrt(-p)) for a prime p = 3 mod 4, and the number j of each shape.
 * A shape is a reduced form ax² + bxy + cy² with b² - 4ac = -p. Its lattice is Z + Zz with z = (-b + sqrt(-p)) / 2a.
 * j has up to 24 digits before the point here, so it is computed with whole numbers in units of 10^-60.
 */
export type Form = readonly [a: number, b: number, c: number];

/** The primes that leave the remainder 3 on division by 4, up to 199. */
export const PRIMES = Array.from({ length: 50 }, (_, i) => 4 * i + 3).filter((n) => {
  for (let d = 3; d * d <= n; d += 2) if (n % d === 0) return false;
  return true;
});

/** The reduced forms: |b| <= a <= c, and b > 0 if |b| = a or a = c. The first is that of the whole ring. */
export function forms(p: number): Form[] {
  const all: Form[] = [];
  for (let a = 1; 3 * a * a <= p; a++)
    for (let b = -a + 1; b <= a; b++) {
      const c = (b * b + p) / (4 * a);
      if (Number.isInteger(c) && c >= a && !(c === a && b < 0)) all.push([a, b, c]);
    }
  return all;
}

const ONE = 10n ** 60n;
const PI = 3141592653589793238462643383279502884197169399375105820974944n;
type Complex = readonly [bigint, bigint];
const times = ([a, b]: Complex, [c, d]: Complex): Complex => [(a * c - b * d) / ONE, (a * d + b * c) / ONE];
const over = ([a, b]: Complex, [c, d]: Complex): Complex => {
  const n = c * c + d * d;
  return [((a * c + b * d) * ONE) / n, ((b * c - a * d) * ONE) / n];
};
const root = (n: bigint) => {
  let x = 1n << BigInt(Math.ceil(n.toString(2).length / 2));
  for (;;) {
    const y = (x + n / x) >> 1n;
    if (y >= x) return x;
    x = y;
  }
};
/** e^z, by the series at z/256 and eight squarings. */
function exp([a, b]: Complex): Complex {
  const z: Complex = [a / 256n, b / 256n];
  let [sum, term]: [Complex, Complex] = [
    [ONE, 0n],
    [ONE, 0n],
  ];
  for (let n = 1n; term[0] || term[1]; n++) {
    const [x, y] = times(term, z);
    term = [x / n, y / n];
    sum = [sum[0] + term[0], sum[1] + term[1]];
  }
  for (let i = 0; i < 8; i++) sum = times(sum, sum);
  return sum;
}

/** j of the lattice of a form, in units of 10^-60: the cube of 1 + 240 sum s3(n) q^n, divided by q prod (1 - q^n)^24. */
export function j([a, b, c]: Form): Complex {
  const [top, a1] = [root(BigInt(4 * a * c - b * b) * ONE * ONE), BigInt(a)];
  const q = exp([(-PI * top) / ONE / a1, (-PI * BigInt(b)) / a1]);
  let [e, d, power]: [Complex, Complex, Complex] = [[ONE, 0n], [ONE, 0n], q];
  for (let n = 1; n <= 28; n++) {
    let s = 0;
    for (let k = 1; k <= n; k++) if (n % k === 0) s += k ** 3;
    e = [e[0] + 240n * BigInt(s) * power[0], e[1] + 240n * BigInt(s) * power[1]];
    d = times(d, [ONE - power[0], -power[1]]);
    power = times(power, q);
  }
  for (let i = 0; i < 3; i++) d = times(d, d);
  return over(times(times(e, e), e), times(q, times(times(d, d), d)));
}

/** With three decimals, rounded, and a thin space between groups of three digits. */
export function digits(v: bigint) {
  const unit = ONE / 1000n;
  const n = ((v < 0n ? -v : v) + unit / 2n) / unit;
  const whole = (n / 1000n).toString().replace(/\B(?=(\d{3})+$)/g, "\u2009");
  return { whole: (v < 0n && n ? "−" : "") + whole, rest: (n % 1000n).toString().padStart(3, "0"), zero: n === 0n };
}

/** The whole number whose cube is next to v. */
export function cubeRoot(v: bigint) {
  const n = v / ONE;
  let r = BigInt(Math.round(Math.cbrt(Number(n))));
  while (r ** 3n > n) r--;
  while ((r + 1n) ** 3n <= n) r++;
  return n - r ** 3n < (r + 1n) ** 3n - n ? r : r + 1n;
}
