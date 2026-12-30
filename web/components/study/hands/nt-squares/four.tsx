"use client";

import Stairs from "./stairs";

const STARTS = [
  { name: "31", from: { m: 6, p: 31, x: [4, 13, 1, 0] } },
  { name: "79", from: { m: 2, p: 79, x: [6, 11, 1, 0] } },
  { name: "103", from: { m: 26, p: 103, x: [51, 8, 3, 2] } },
  { name: "12, not a prime", from: { m: 4, p: 12, x: [6, 2, 2, 2] } },
];

/** The descent for sums of four squares, with one number that is not a prime. */
export default function Four() {
  return <Stairs starts={STARTS} />;
}
