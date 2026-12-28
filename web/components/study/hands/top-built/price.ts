// What the open sets of a space with three points cost: maps out of it become continuous, and maps into it cease to be.
// The other space is S = {off, on}, where only {off} is not open.
import { generated, points } from "../top-nearness/family.ts";

/** The continuous maps from X to S, each given by the set where it is on. */
export const out = (open: number[]) => open;
/** The continuous maps from S to X, as [place of off, place of on]: every open set around the first contains the second. */
export const into = (open: number[]) => [0, 1, 2].flatMap((a) => [0, 1, 2].filter((b) => open.every((u) => !(u & (1 << a)) || u & (1 << b))).map((b): [number, number] => [a, b]));
/** What one has to take besides, if one takes these sets. */
export const besides = (taken: number[]) => generated(taken).filter((s) => !taken.includes(s) && points(s).length % 3 !== 0);
