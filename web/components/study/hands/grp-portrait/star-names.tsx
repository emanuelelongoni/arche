"use client";

import { Naming } from "./naming";

const times = (a: number, n: number) => Array.from({ length: n }, (_, x) => {
  // the place that carries the name x is a·x, so the line from name to name takes steps of a places
  for (let k = 0; k < n; k++) if ((a * k) % n === x) return k;
  return x;
});
const FROM: [string, number[]][] = [
  ["Five, every second", times(2, 5)],
  ["Two exchanged", [1, 0, 2, 3, 4]],
  ["Seven, every third", times(3, 7)],
  ["Eight, every third", times(3, 8)],
];

/** Points on a circle joined in the order of their names. */
export default function StarNames() {
  return <Naming from={FROM} star />;
}
