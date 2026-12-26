"use client";
import type { ReactNode } from "react";
import { TRANSLATES, Translates, type TranslatesState } from "./Translates";
import { COUNTS, Counts, type CountsState } from "./Counts";
import { RUNS, Runs, type RunsState } from "./Runs";
import { PAIRS, Pairs, type PairsState } from "./Pairs";

/** Things that compute, to be set in a reading, on a page or on a whiteboard. Each keeps its own state. */
export const OBJECTS: Record<string, { title: string; about: string; width: number; first: unknown; show: (state: unknown, set: (s: unknown) => void) => ReactNode }> = {
  pairs: {
    title: "Products of two subsets",
    about: "Every product of an element of H and one of K, and which agree",
    width: 460,
    first: PAIRS,
    show: (s, set) => <Pairs state={s as PairsState} onChange={set} />,
  },
  translates: {
    title: "Sliding a subset",
    about: "Choose a subset of ℤ/n and see all the sets one gets by moving it",
    width: 500,
    first: TRANSLATES,
    show: (s, set) => <Translates state={s as TranslatesState} onChange={set} />,
  },
  runs: {
    title: "Sums of a run",
    about: "Which numbers are sums of consecutive numbers, or of numbers that go up by 2, 3 or 4",
    width: 460,
    first: RUNS,
    show: (s, set) => <Runs state={s as RunsState} onChange={set} />,
  },
  counts: {
    title: "Sylow counts",
    about: "How many Sylow subgroups a group with n elements may have, for each prime",
    width: 460,
    first: COUNTS,
    show: (s, set) => <Counts state={s as CountsState} onChange={set} />,
  },
};
