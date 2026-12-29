// What the server gives the crown.
import type { Crown, Tie, Unit } from "./layout";

/** A reading: written, with its atoms gathered, or a question that stands in the plan. */
export type State = "written" | "gathered" | "planned";

export interface ReadingIn {
  question: string;
  state: State;
  href: string | null;
}
export interface InquiryIn extends Unit {
  id: string;
  /** Only an inquiry that is designed or written has a short name. */
  title: string | null;
  question: string;
  readings: ReadingIn[];
}
/** A page of its own that is written: a treatise, a subject, an arc or a page of the atlas. */
export interface PageIn {
  title: string;
  question: string;
  href: string;
}
/** One idea through several subjects (an arc), or a question to ask of everything (a page of the atlas). */
export interface ThreadIn {
  page: PageIn | null;
  id: string;
  title: string;
  about: string;
  steps: { at: number; says: string }[];
}
export interface CrownIn {
  subjects: { id: string; title: string; about: string; href: string; page: PageIn | null }[];
  /** The parts of the subjects. The plan calls them treatises; here only a text that is written is one. */
  parts: { id: string; title: string; about: string; page: PageIn | null }[];
  inquiries: InquiryIn[];
  /** From, to, weight, and 1 for a need: there are many, and the page carries them. */
  links: [number, number, number, 0 | 1][];
  ideas: ThreadIn[];
  /** The first step is what stands in the middle when the question is asked. */
  questions: ThreadIn[];
  /** Where everything stands at first. */
  home: Crown;
  /** The same for a window that is higher than wide, where names need more of the width. */
  tall: Crown;
}

export const tiesOf = (d: CrownIn): Tie[] => d.links.map(([from, to, weight, need]) => ({ from, to, weight, need: !!need }));

/** What can be chosen. */
export type Pick = { type: "subject" | "part" | "inquiry" | "idea" | "question"; index: number };
export const samePick = (a: Pick | null, b: Pick | null) => a?.type === b?.type && a?.index === b?.index;

/** The levels, from the widest to the nearest. The first three open a list, the others are distances. */
export const LISTS = ["atlas", "arcs", "treatises"] as const;
export const DISTANCES = ["subjects", "inquiries", "readings"] as const;
export type List = (typeof LISTS)[number];
export type Distance = (typeof DISTANCES)[number];

export const nameOf = (q: InquiryIn) => q.title ?? q.question;

/** Room for the name of a subject, in the units of the crown. */
export const clearing = (title: string, tall: boolean) => (tall ? { wide: title.length * 0.036 + 0.04, high: 0.075 } : { wide: title.length * 0.0275 + 0.04, high: 0.085 });
