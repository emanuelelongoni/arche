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
  /** Where numbers are asked for: the key as the file writes it. */
  written?: string[];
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

/** A number exactly as it was written: the fraction n/d, with d > 0, and how many digits stand after the point, or null for one written with a stroke. */
interface Written {
  n: bigint;
  d: bigint;
  places: number | null;
}
/** What a reader or a file writes for a number: whole, with a point or a comma, as a fraction or a mixed number, with any sign for minus. What can be read in two ways, such as 1,080, is no number here. */
export function exactly(s: string): Written | null {
  const t = s.trim().replace(/^[−–]/, "-").replace(/^(-?)\s+/, "$1").replace(/\s*\/\s*/, "/");
  if (/^-?0*[1-9]\d*,\d{3}$/.test(t)) return null;
  const m = /^(-?)(?:(\d+)\s+(?=[1-9]\d*\/))?(\d+|\d{1,3}(?:\s\d{3})+|\d*[.,]\d+)(?:\/(\d+))?$/.exec(t);
  if (!m || t.length > 200) return null;
  const [whole, part = ""] = m[3].replace(/\s/g, "").split(/[.,]/);
  const d = 10n ** BigInt(part.length) * BigInt(m[4] ?? 1);
  if (!d) return null;
  const n = BigInt(whole + part) + BigInt(m[2] ?? 0) * d;
  return { n: m[1] ? -n : n, d, places: m[4] ? null : part.length };
}
/** The same as a number for the machine, which may be rounded, or NaN. */
export function numberOf(s: string): number {
  const w = exactly(s);
  return w ? Number(w.n) / Number(w.d) : NaN;
}
/** Whether two numbers differ by at most half a unit in the given place after the point. */
const within = (a: Written, b: Written, places: number) => {
  const gap = a.n * b.d - b.n * a.d;
  return 2n * (gap < 0n ? -gap : gap) * 10n ** BigInt(places) <= a.d * b.d;
};
/**
 * Whether what a reader typed is the number of the key, as the file writes it. Both are compared as fractions, without rounding by the machine.
 * An equal number is right. So is a decimal number that has three or more digits after the point and is the key rounded to as many, but not to 0.
 * A key written with two digits after the point may be a rounded one, as where a question asks for two decimals, and so may one with more than four, such
 * as 0.6666667. There half of the last digit is allowed, but for a fraction only with the longer keys.
 */
export function answers(typed: string, key: string): boolean {
  const [x, k] = [exactly(typed), exactly(key)];
  if (!x || !k) return false;
  if (x.n * k.d === k.n * x.d) return true;
  if (x.places !== null && x.places >= 3 && x.n && k.n % k.d && within(x, k, x.places)) return true;
  return k.places !== null && (k.places > 4 || (k.places === 2 && x.places !== null)) && within(x, k, k.places);
}
/** A number of the key as the reader sees it: a short decimal number, or a fraction. */
export function shown(x: number): string {
  if (x && Math.abs(x) < 1e-3 && Math.abs(1 / x - Math.round(1 / x)) < 1e-6) return `${x < 0 ? "−" : ""}1/${Math.abs(Math.round(1 / x))}`;
  if ((String(x).split(".")[1]?.length ?? 0) < 5) return String(x).replace("-", "−");
  for (let q = 2; q <= 100; q++) if (Math.abs(x * q - Math.round(x * q)) < 1e-5) return `${x < 0 ? "−" : ""}${Math.abs(Math.round(x * q))}/${q}`;
  for (let q = 101; q <= 5000; q++) if (Math.abs(x * q - Math.round(x * q)) < 1e-9) return `${x < 0 ? "−" : ""}${Math.abs(Math.round(x * q))}/${q}`;
  return String(Number(x.toPrecision(4))).replace("-", "−");
}
/** Places of the right options, or the right numbers, whatever form the file gives them in. */
export const keyOf = (answer: unknown): number[] => (typeof answer === "boolean" ? [answer ? 0 : 1] : Array.isArray(answer) ? answer.map((a) => (typeof a === "string" ? numberOf(a) : Number(a))) : typeof answer === "number" ? [answer] : []);

/** The numbers of a key as the file writes them, so that 1/1024 stays a fraction. */
export const writtenOf = (answer: unknown): string[] => [answer].flat().map((a) => (typeof a === "number" && /e/.test(String(a)) ? a.toFixed(20).replace(/0+$/, "") : String(a)));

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
    ...(f.form === "numbers" && { written: writtenOf(c.answer) }),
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
