// The views of the catalogue: what the server gives each of them. Why there are five: "The views" in DESIGN.md.

export const VIEWS = {
  "rests-on": { tab: "Rests on", title: "What rests on what", about: "Each leaf is a reading. It stands above everything it needs, so the higher it is, the longer the way to it.", find: "A reading" },
  "throws-light-on": { tab: "Throws light on", title: "What throws light on what", about: "A lamp hangs over each statement that helps to see others. The more it helps to see, the brighter it is.", find: "A theorem or a definition" },
  "is-a-case-of": { tab: "Is a case of", title: "What is a case of what", about: "At the top hangs the general statement, and below it what it says in particular cases. A dashed wire leads to a second statement that covers the same case.", find: "A theorem or a definition" },
  "is-made-of": { tab: "Is made of", title: "What is made of what", about: "One question put to all of mathematics, at the top, comes down through arcs, subjects, treatises and inquiries to the single readings.", find: "A treatise, an inquiry or a reading" },
  "is-proved-by": { tab: "Is proved by", title: "What is proved by what", about: "Each thread is an idea of proof, and each knot the theorems it proves in one subject. The ideas that reach the most subjects are at the top.", find: "An idea of proof" },
} as const;
export type ViewName = keyof typeof VIEWS;
export const viewNames = Object.keys(VIEWS) as ViewName[];

export interface Item {
  /** The id of the reading or the atom, or the address of a page above the readings. */
  id: string;
  title: string;
  /** Index of its subject, or -1 for what goes through all of them. */
  subject: number;
  /** Where it is read. */
  href: string;
  /** For a statement, its family. For a page above the readings, its question. */
  note?: string;
  /** Its storey, for the view of the levels. */
  floor?: number;
}
/** From above to below, with the reason where somebody wrote one. */
export type Tie = [above: number, below: number, why?: string];
export interface OrderIn {
  subjects: { id: string; title: string }[];
  items: Item[];
  ties: Tie[];
}
/** An idea of proof, and the statements it proves, by subject. */
export interface Idea extends Omit<Item, "subject" | "note"> {
  gist: string;
  by: [subject: number, statements: number[]][];
}
export interface ClothIn {
  subjects: OrderIn["subjects"];
  statements: { id: string; title: string }[];
  ideas: Idea[];
}
export const FLOORS = ["Atlas", "Arcs", "Subjects", "Treatises", "Inquiries", "Readings"];
export const FLOOR = ["Atlas", "Arc", "Subject", "Treatise", "Inquiry", "Reading"];
