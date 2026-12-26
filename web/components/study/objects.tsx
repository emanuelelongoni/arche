"use client";
import type { ReactNode } from "react";
import { TRANSLATES, Translates, type TranslatesState } from "./Translates";
import { COUNTS, Counts, type CountsState } from "./Counts";
import { PAIRS, Pairs, type PairsState } from "./Pairs";
import { REGIONS, Regions, type RegionsState } from "./Regions";
import { GLEEB, Gleeb, type GleebState } from "./Gleeb";
import { SWINGS, Swings, type SwingsState } from "./motion/Swings";
import { CLICKS, Clicks, type ClicksState } from "./motion/Clicks";
import { DECKS, Decks, type DecksState } from "./motion/Decks";
import { BOAT, Boat, type BoatState } from "./motion/Boat";
import "./motion/motion.css";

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
  counts: {
    title: "Sylow counts",
    about: "How many Sylow subgroups a group with n elements may have, for each prime",
    width: 460,
    first: COUNTS,
    show: (s, set) => <Counts state={s as CountsState} onChange={set} />,
  },
  regions: {
    title: "Fish and swimmers",
    about: "Move things between two sets, and see which sentences with every, some, no, most and only change",
    width: 560,
    first: REGIONS,
    show: (s, set) => <Regions state={s as RegionsState} onChange={set} />,
  },
  gleeb: {
    title: "Learn a new word",
    about: "Learn an invented word from examples, as in the experiments, and test yourself",
    width: 420,
    first: GLEEB,
    show: (s, set) => <Gleeb state={s as GleebState} onChange={set} />,
  },
  swings: {
    title: "Swings on a thread",
    about: "Enter lengths and times that you have measured, and see which power they follow",
    width: 520,
    first: SWINGS,
    show: (s, set) => <Swings state={s as SwingsState} onChange={set} />,
  },
  clicks: {
    title: "Nuts on a thread",
    about: "Let a thread with nuts fall, and hear when they arrive",
    width: 460,
    first: CLICKS,
    show: (s, set) => <Clicks state={s as ClicksState} onChange={set} />,
  },
  decks: {
    title: "Who is moving?",
    about: "Three bodies and four events, for observers with different velocities",
    width: 460,
    first: DECKS,
    show: (s, set) => <Decks state={s as DecksState} onChange={set} />,
  },
  boat: {
    title: "A collision from a boat",
    about: "Let two bodies collide, steer the boat, and see what is kept",
    width: 480,
    first: BOAT,
    show: (s, set) => <Boat state={s as BoatState} onChange={set} />,
  },
};
