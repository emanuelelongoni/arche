// What a drill needs in the browser: its words with the mathematics set, and its key. The files are
// described in library/drills/README.md.
import type { CheckView } from "./check";
import type { Signs } from "./study/signs";

export interface DrillView {
  id: string;
  /** For a drill whose numbers change, the case that was drawn. */
  case?: string;
  form: "yesno" | "choice" | "numbers" | "fault" | "make";
  question: string;
  explanation: string;
  /** Options, or the lines of a faulty proof. */
  options?: string[];
  /** What is wrong with an option, for each. */
  notes?: string[];
  many?: boolean;
  /** Options so short that several stand side by side. */
  brief?: boolean;
  /** Labels of the numbers asked for, `head` where a new row of a table begins. */
  rows?: { label: string; head?: string }[];
  make?: string;
  /** Yes is 0 and no is 1; places are counted from 0. */
  answer: number[];
  /** Which wrong answers show a mistake that comes back. */
  signs?: Signs[];
}

export type PileItem = { type: "drill"; drill: DrillView } | { type: "check"; check: CheckView } | { type: "family"; name: string };

export interface PileView {
  /** The name under which the browser keeps how far a reader has come. */
  id: string;
  title: string;
  show: number;
  note: string;
  items: PileItem[];
  /** The certificates of what is in the pile. */
  lean: { declaration: string; scope: string }[];
}

/** A family as it goes to the browser: the words, and the list of cases that Lean wrote. */
export interface FamilyView {
  name: string;
  form: DrillView["form"];
  many?: boolean;
  draw?: "variant";
  question: string | Record<string, string>;
  question_end?: string;
  world_notes?: Record<string, string>;
  explanation: string | Record<string, string>;
  options?: string[];
  rows?: string[];
  cases: { case: string; world?: string; variant?: string; slots: Record<string, string>; options?: string[]; notes?: string[]; answer: boolean | number | number[] }[];
}

/** Places of the right options, whatever form the file gives them in. */
export const keyOf = (answer: unknown): number[] => (typeof answer === "boolean" ? [answer ? 0 : 1] : Array.isArray(answer) ? answer.map(Number) : typeof answer === "number" ? [answer] : []);

/** Whether options are short enough to stand side by side: their length without the marks of LaTeX. */
export const isBrief = (options: string[]) => options.every((o) => o.replace(/\\[A-Za-z]+|[$\\{},]/g, "").length < 16);

/** A brace that is no slot, as in ^{-1}, stays. */
const fill = (t: string, slots: Record<string, string>) => t.replace(/\{([A-Za-z]+)\}/g, (whole, k: string) => slots[k] ?? whole);

/** One case of a family in the words of the family. `say` sets a text, `line` one without a paragraph. */
export function caseOf(f: FamilyView, c: FamilyView["cases"][number], say: (s: string) => string, line: (s: string) => string): DrillView {
  const words = (t: string | Record<string, string>) => fill(typeof t === "string" ? t : (t[c.variant ?? ""] ?? ""), c.slots);
  const options = c.options ?? f.options;
  return {
    id: f.name,
    case: c.case,
    form: f.form,
    question: say([words(f.question), f.world_notes?.[c.world ?? ""], f.question_end].filter(Boolean).join(" ")),
    explanation: say(words(f.explanation)),
    options: options?.map(line),
    notes: c.notes?.map(line),
    many: f.many,
    brief: options && isBrief(options),
    rows: f.rows?.map((r) => ({ label: line(fill(r, c.slots)) })),
    answer: keyOf(c.answer),
  };
}

/** A case not met before, as long as there is one. With `draw: variant` the kind of case is drawn first. */
export function draw(f: FamilyView, met: string[], random: () => number = Math.random): FamilyView["cases"][number] {
  const any = <T>(list: T[]) => list[Math.floor(random() * list.length)];
  const fresh = f.cases.filter((c) => !met.includes(c.case));
  const left = fresh.length ? fresh : f.cases;
  if (f.draw !== "variant") return any(left);
  const kind = any([...new Set(left.map((c) => c.variant))]);
  return any(left.filter((c) => c.variant === kind));
}
