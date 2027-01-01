// Twelve hours 0 to 11 in heaps: `heap[h]` is the number of the heap of h.
export const HOURS = [...Array(12).keys()];
export const KEYS = [
  { name: "the sum of two hours", of: (a: number, b: number) => (a + b) % 12 },
  { name: "the later of two hours", of: (a: number, b: number) => Math.max(a, b) },
];

/** Two members of one heap and a third hour for which the results lie in different heaps, or null if the heaps calculate. */
export function fault(heap: number[], of: (a: number, b: number) => number) {
  for (const a of HOURS) for (const b of HOURS) if (a < b && heap[a] === heap[b]) for (const c of HOURS) if (heap[of(a, c)] !== heap[of(b, c)]) return { a, b, c };
  return null;
}
/** The same heaps, numbered in the order in which they appear. */
export function tidy(heap: number[]) {
  const seen = [...new Set(heap)];
  return heap.map((h) => seen.indexOf(h));
}
/** The next heap for one hour: through all that there are, then a new one, up to `most`. */
export function moved(heap: number[], h: number, most = 6) {
  const others = new Set(heap.filter((_, i) => i !== h)).size;
  const rest = tidy(heap.map((x, i) => (i === h ? -1 : x)).filter((x) => x !== -1));
  const full = [...rest.slice(0, h), heap[h], ...rest.slice(h)];
  const now = heap.some((x, i) => i !== h && x === heap[h]) ? rest[HOURS.filter((i) => i !== h).findIndex((i) => heap[i] === heap[h])] : others;
  full[h] = (now + 1) % Math.min(others + 1, most);
  return tidy(full);
}

/** The hours by their remainders: rows by m, columns by n. */
export const places = (m: number, n: number) => [...Array(m).keys()].map((r) => [...Array(n).keys()].map((s) => HOURS.filter((h) => h % m === r && h % n === s)));
/** A heap of n hours in columns: never more than four under each other. */
export const rowsOf = (n: number) => ({ gridTemplateRows: `repeat(${n > 6 ? 4 : n > 4 ? 3 : n}, auto)` });

export const gcd = (a: number, b: number): number => (b ? gcd(b, a % b) : Math.abs(a));
export const lcm = (a: number, b: number) => (a * b) / gcd(a, b);
