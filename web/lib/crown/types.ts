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
/** One idea through several subjects, or a question to ask of everything. */
export interface ThreadIn {
  id: string;
  title: string;
  about: string;
  steps: { at: number; says: string }[];
}
export interface CrownIn {
  subjects: { id: string; title: string; about: string; href: string }[];
  treatises: { id: string; title: string; about: string; href: string }[];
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
export type Pick = { type: "subject" | "treatise" | "inquiry" | "idea" | "question"; index: number };
export const samePick = (a: Pick | null, b: Pick | null) => a?.type === b?.type && a?.index === b?.index;

/** The levels, from the widest to the nearest. Ideas and questions go through all subjects. */
export const LEVELS = ["questions", "ideas", "subjects", "treatises", "inquiries", "readings"] as const;
export type Level = (typeof LEVELS)[number];

export const nameOf = (q: InquiryIn) => q.title ?? q.question;

/** Room for the name of a subject, in the units of the crown. */
export const clearing = (title: string, tall: boolean) => (tall ? { wide: title.length * 0.036 + 0.04, high: 0.075 } : { wide: title.length * 0.0275 + 0.04, high: 0.085 });
