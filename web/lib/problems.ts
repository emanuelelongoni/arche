// The hard problems and what stands at the end of a path, from library/problems. The formats are in the README there.
import { existsSync, readFileSync, readdirSync } from "node:fs";
import path from "node:path";
import { parse } from "yaml";
import { developments } from "./developments";
import { inline, labelHtml, md } from "./render";
import { ROOT } from "./repo";

const FOLDER = path.join(ROOT, "library", "problems");
const SIZES = { minutes: "some minutes", evening: "an evening", days: "some days" } as const;

interface RawHard {
  follows: string[];
  size: keyof typeof SIZES;
  lab?: string;
  helps: string[];
  found: string;
  next: { ask: string; answer: string };
  origin: string;
}
export interface Place {
  href: string;
  title: string;
}
export interface Hard {
  id: string;
  follows: Place[];
  size: string;
  lab?: string;
  helps: string[];
  found: string;
  next: { ask: string; answer: string };
  origin: string;
}
const placeOf = (dev: string): Place => ({ href: `/read/${dev}`, title: inline(developments().get(dev)?.title ?? dev) });

let raw: Map<string, RawHard> | undefined;
const all = () =>
  (raw ??= new Map(
    (existsSync(FOLDER) ? readdirSync(FOLDER) : [])
      .filter((f) => f.endsWith(".yaml"))
      .map((f) => [f.slice(0, -5), parse(readFileSync(path.join(FOLDER, f), "utf8")) as RawHard]),
  ));

/** What the page of a hard problem has beside its question and its solution, or null for any other problem. */
export function hardOf(id: string): Hard | null {
  const h = all().get(id);
  return h ? { id, follows: h.follows.map(placeOf), size: SIZES[h.size], lab: h.lab, helps: h.helps.map((x) => md(x)), found: md(h.found), next: { ask: md(h.next.ask), answer: md(h.next.answer) }, origin: inline(h.origin) } : null;
}
/** The hard problems that a reading leads to. */
export const hardAfter = (dev: string): Place[] => [...all()].filter(([, h]) => h.follows.includes(dev)).map(([id]) => ({ href: `/atom/${id}`, title: labelHtml(id) }));

interface RawQuestion {
  id: string;
  title?: string;
  ask: string;
  answer: string;
  back: string[];
}
interface RawPath {
  moves: { id: string; ask: string; move: string; from: string[] }[];
  review: RawQuestion[];
  challenge: string[];
  paper: { minutes: number; choose: number; first: RawQuestion[]; second: RawQuestion[] };
}
export interface Move {
  /** The reader's words are kept under this name, so it never changes. */
  id: string;
  ask: string;
  move: string;
  from: Place[];
}
export interface Question {
  id: string;
  title: string;
  ask: string;
  answer: string;
  source: string;
  back: Place[];
}
export interface Practice {
  moves: Move[];
  review: Question[];
  challenge: { id: string; href: string; title: string }[];
  paper: { minutes: number; choose: number; first: Question[]; second: Question[] };
}

const PATHS = path.join(FOLDER, "paths");
/** The inquiries whose end is written. */
export const practices = () => (existsSync(PATHS) ? readdirSync(PATHS) : []).filter((f) => f.endsWith(".yaml")).map((f) => f.slice(0, -5));

export function practiceOf(inquiry: string): Practice | null {
  const file = path.join(PATHS, `${inquiry}.yaml`);
  if (!existsSync(file)) return null;
  const p = parse(readFileSync(file, "utf8")) as RawPath;
  const question = (part: string) => (q: RawQuestion) => ({ id: `practice.${inquiry}/${part}.${q.id}`, title: q.title ? inline(q.title) : "", ask: md(q.ask), answer: md(q.answer), source: q.ask, back: q.back.map(placeOf) });
  return {
    moves: p.moves.map((m) => ({ id: `practice.${inquiry}/move.${m.id}`, ask: md(m.ask), move: md(m.move), from: m.from.map(placeOf) })),
    review: p.review.map(question("review")),
    challenge: p.challenge.map((id) => ({ id, href: `/atom/${id}`, title: labelHtml(id) })),
    paper: { ...p.paper, first: p.paper.first.map(question("paper")), second: p.paper.second.map(question("paper")) },
  };
}
