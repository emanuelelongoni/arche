/** Two events on n equally likely outcomes: how many outcomes lie in A, in B, in both. */
export function count(a: boolean[], b: boolean[]) {
  const n = a.length;
  const both = a.filter((x, i) => x && b[i]).length;
  const [A, B] = [a.filter(Boolean).length, b.filter(Boolean).length];
  return { n, A, B, both, free: both * n === A * B, sure: A === 0 || A === n || B === 0 || B === n };
}

/** How many of the 2^n events are independent of an event with A of n equally likely outcomes. */
export function partners(A: number, n: number) {
  const choose = (m: number, k: number) => Array.from({ length: k }, (_, i) => i).reduce((c, i) => (c * (m - i)) / (i + 1), 1);
  let sum = 0;
  for (let b = 0; b <= n; b++) if ((A * b) % n === 0) sum += choose(A, (A * b) / n) * choose(n - A, b - (A * b) / n);
  return sum;
}
