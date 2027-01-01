/** Two events on n equally likely outcomes: how many outcomes lie in A, in B, in both. */
export function count(a: boolean[], b: boolean[]) {
  const n = a.length;
  const both = a.filter((x, i) => x && b[i]).length;
  const [A, B] = [a.filter(Boolean).length, b.filter(Boolean).length];
  return { n, A, B, both, free: both * n === A * B, sure: A === 0 || A === n || B === 0 || B === n };
}
