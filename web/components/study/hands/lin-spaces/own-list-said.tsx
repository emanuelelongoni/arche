"use client";

import { Scrub, signed } from "../kit";
import { whole } from "../lin-shared/parts";
import { good, sum } from "./lists";
import { list } from "./own";

/** The sentences of the opening, for whatever two numbers stand in them. */
export default function OwnListSaid() {
  const { x, y } = list.use();
  const a = good(x, y);
  const pull = (value: number, label: string, on: (v: number) => void) => <Scrub value={value} min={-9} max={9} label={label} on={on} />;
  return (
    <p>
      Somebody who starts with {pull(x, "The first number", (v) => list.set({ x: v }))} and {pull(y, "The second number", (v) => list.set({ y: v }))} gets {a.map(whole).join(", ")}. The seventh is {signed(a[6])}, and the sum is {whole(sum(a))} = 11 · {a[6] < 0 ? `(${signed(a[6])})` : a[6]}. Try it with numbers of your own, negative ones if you like.
    </p>
  );
}
