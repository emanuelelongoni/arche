"use client";

import Stairs from "./stairs";

const STARTS = [
  { name: "773", from: { m: 130, p: 773, x: [317, 1] } },
  { name: "1009", from: { m: 218, p: 1009, x: [469, 1] } },
  { name: "10037", from: { m: 1066, p: 10037, x: [3271, 1] } },
];

/** The descent for sums of two squares. */
export default function Descent() {
  return <Stairs starts={STARTS} />;
}
