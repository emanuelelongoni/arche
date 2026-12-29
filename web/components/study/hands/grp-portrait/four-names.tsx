"use client";

import { Naming } from "./naming";

const FROM: [string, number[]][] = [
  ["Two neighbours", [1, 0, 2, 3]],
  ["As before", [0, 1, 2, 3]],
  ["Two opposite", [2, 1, 0, 3]],
  ["One place on", [1, 2, 3, 0]],
];

/** The table with four people: which exchanges of name tags give the same list of eight motions? */
export default function FourNames() {
  return <Naming from={FROM} />;
}
