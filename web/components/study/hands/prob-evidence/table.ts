/** Four tickets from a box with the numbers 1 to N: the chance that the largest is at most m. */
export const atMost = (m: number, N: number) => {
  let p = 1;
  for (let i = 0; i < 4; i++) p *= Math.max(0, m - i) / (N - i);
  return m >= N ? 1 : p;
};

/** Whether a box with N tickets is not rejected by the largest ticket m. */
export const kept = (m: number, N: number) => m >= 4 && m <= N && atMost(m, N) > 0.05;

/** The largest box that the ticket m does not reject. */
export const last = (m: number) => {
  let N = m;
  while (kept(m, N + 1)) N++;
  return N;
};

/** The smallest ticket that does not reject the box N. */
export const first = (N: number) => {
  let m = 4;
  while (!kept(m, N)) m++;
  return m;
};

/** The chance that the list contains the box N. */
export const promise = (N: number) => 1 - (first(N) > 4 ? atMost(first(N) - 1, N) : 0);

export function draw(N: number, random = Math.random) {
  const out: number[] = [];
  while (out.length < 4) {
    const t = 1 + Math.floor(random() * N);
    if (!out.includes(t)) out.push(t);
  }
  return out.sort((a, b) => a - b);
}
