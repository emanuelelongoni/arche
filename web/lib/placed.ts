// The readings that can be placed, from library/placement and the plan. Imports only types of ours, so that
// the simulation reads it with the same code.
import { existsSync, readFileSync } from "node:fs";
import path from "node:path";
import { parse } from "yaml";
import { groundOnSite } from "./subjectKeys.ts";
import type { Plan, PlanInquiry, PlanReading } from "./plan";

export interface Asked {
  drill?: string;
  check?: string;
  say?: string;
  needs?: string[];
}
export interface Placed {
  /** `inquiry/reading`. */
  id: string;
  inquiry: PlanInquiry;
  reading: PlanReading;
  /** The name of its subject, a tree of the plan. */
  tree: string;
  needs: number[];
  questions: Asked[];
}

/** What the files of the trees say in a folder: every tree of the plan that has one there, in the order of the plan. */
const files = <T>(plan: Plan, ...folder: string[]): [tree: string, file: T][] =>
  plan.trees.map((t) => [t.id, path.join(...folder, `${t.id}.yaml`)] as const).flatMap(([t, f]): [string, T][] => (existsSync(f) ? [[t, parse(readFileSync(f, "utf8")) as T]] : []));

/** Every reading that has questions, each after the readings it needs. */
export function placed(root: string, plan: Plan): Placed[] {
  const lists = files<{ readings: Record<string, Asked[]> }>(plan, root, "library", "placement");
  const asked: Record<string, Asked[]> = Object.assign({}, ...lists.map(([, f]) => f.readings));
  const tree = new Map(lists.flatMap(([t, f]) => Object.keys(f.readings).map((r) => [r, t] as const)));
  const all = new Map<string, { inquiry: PlanInquiry; reading: PlanReading }>(plan.trees.flatMap((t) => t.treatises.flatMap((s) => s.inquiries.flatMap((inquiry) => inquiry.readings.map((reading) => [`${inquiry.id}/${reading.id}`, { inquiry, reading }] as const)))));
  const out: Placed[] = [];
  const add = (id: string): number => {
    const at = out.findIndex((p) => p.id === id);
    if (at >= 0) return at;
    const r = all.get(id);
    if (!r) throw new Error(`library/placement: the plan has no reading ${id}`);
    const needs = Object.keys(r.reading.needs).filter((n) => asked[n]).map(add);
    return out.push({ id, ...r, tree: tree.get(id)!, needs, questions: asked[id] }) - 1;
  };
  Object.keys(asked).forEach(add);
  return out;
}

/** A step from readings that the reader has: deeper into them, or into another subject. */
export interface Step {
  kind: "deepen" | "expand";
  /** The places of the readings it starts from. */
  from: number[];
  /** An atom, or `inquiry/reading` of the plan. */
  to: string;
  ask: string;
  why: string;
  /** The subject it leads to, if another. */
  in?: string;
  /** What it uses beyond the readings, from library/drills/background.yaml. */
  needs: string[];
  /** The idea of the plan that it follows. */
  idea?: string;
}
interface Written {
  to: string;
  /** Not for a reading of the plan, which has its own question. */
  ask?: string;
  why: string;
  in?: string;
  after?: string[];
  needs?: string[];
}

/** The steps that are written for the readings, and those that follow an idea of the plan into another tree. */
export function steps(root: string, plan: Plan, readings: Placed[]): Step[] {
  const lists = files<Partial<Record<Step["kind"], Record<string, Written[]>>>>(plan, root, "library", "placement", "steps").map(([, f]) => f);
  const at = (id: string) => {
    const i = readings.findIndex((r) => r.id === id);
    if (i < 0) throw new Error(`library/placement/steps: ${id} is not placed`);
    return i;
  };
  const planned = new Map<string, { ask: string; in: string }>(plan.trees.flatMap((t) => t.treatises.flatMap((s) => s.inquiries.flatMap((q) => q.readings.map((r) => [`${q.id}/${r.id}`, { ask: r.question, in: t.title }] as const)))));
  const written = (["deepen", "expand"] as const).flatMap((kind) =>
    lists.flatMap((file) => Object.entries(file[kind] ?? {})).flatMap(([id, list]) =>
      list.map(({ after = [], needs = [], ...s }): Step => {
        const ask = s.ask ?? planned.get(s.to)?.ask;
        if (!ask) throw new Error(`library/placement/steps: ${s.to} has no question`);
        return { kind, from: [id, ...after].map(at), needs, in: planned.get(s.to)?.in, ...s, ask };
      }),
    ),
  );
  // A page that was written since may show the target itself: then it is no step further. tools/placement.py names these.
  const further = written.filter((s) => {
    const page = readings[s.from[0]].reading.exists;
    return !page || !new RegExp(`(?<![\\w.-])${s.to.replaceAll(".", "\\.")}(?![\\w-])`).test(readFileSync(path.join(root, "library", "developments", `${page}.md`), "utf8"));
  });
  return [...further, ...ideas(plan, readings)];
}

/**
 * An idea of the plan goes through inquiries of several trees. From the first that is placed it leads to those of
 * other trees that are designed and begin with a written reading, if that needs nothing that cannot be placed.
 */
function ideas(plan: Plan, readings: Placed[]): Step[] {
  const inquiries = new Map(plan.trees.flatMap((t) => t.treatises.flatMap((s) => s.inquiries.map((q) => [q.id, { q, tree: t }] as const))));
  const at = (test: (r: Placed) => boolean) => readings.findIndex(test);
  return plan.arcs.flatMap((arc) => {
    const start = arc.steps.find(([q]) => at((r) => r.inquiry.id === q) >= 0);
    if (!start) return [];
    // Whoever has the first reading of the inquiry on its spine has met the idea.
    const first = at((r) => r.inquiry.id === start[0] && r.reading.role === "spine");
    return arc.steps.flatMap(([id, what]): Step[] => {
      const there = inquiries.get(id);
      const entry = there?.q.readings[0];
      if (!there?.q.designed || !entry?.exists || there.tree.id === inquiries.get(start[0])!.tree.id) return [];
      const needs = Object.keys(entry.needs).map((n) => at((r) => r.id === n));
      if (first < 0 || needs.includes(-1)) return [];
      return [{ kind: "expand", from: [...new Set([first, ...needs])], to: `${id}/${entry.id}`, ask: entry.question, why: `${start[1]} ${what}`, in: there.tree.title, needs: [], idea: arc.title }];
    });
  });
}

/** A path of library/paths: an idea that runs through several subjects. */
export interface Course {
  id: string;
  title: string;
  question: string;
  about: string;
  /** What it has to do with what a reader knows from elsewhere, by the names of `backgrounds`. */
  for: Record<string, string>;
  /** The places of the readings of each station. */
  stations: { title: string; why: string; read: number[] }[];
}
export function courses(root: string, readings: { id: string }[]): { backgrounds: Record<string, string>; paths: Course[] } {
  const f = path.join(root, "library", "paths", "ideas.yaml");
  if (!existsSync(f)) return { backgrounds: {}, paths: [] };
  const shown = (of: Record<string, string>) => Object.fromEntries(Object.entries(of).filter(([k]) => groundOnSite(k)));
  const { backgrounds, paths } = parse(readFileSync(f, "utf8")) as { backgrounds: Record<string, string>; paths: (Omit<Course, "stations"> & { stations: { title: string; why: string; read: string[] }[] })[] };
  const at = (id: string) => {
    const i = readings.findIndex((r) => r.id === id);
    if (i < 0) throw new Error(`library/paths: ${id} is not placed`);
    return i;
  };
  return { backgrounds: shown(backgrounds), paths: paths.map((p) => ({ ...p, for: shown(p.for ?? {}), stations: p.stations.map((s) => ({ ...s, read: s.read.map(at) })) })) };
}
