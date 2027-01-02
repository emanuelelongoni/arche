// The real plan as `/next` sees it, without its texts as HTML, and readers about whom everything is certain.
import path from "node:path";
import { courses, placed } from "../../lib/placed.ts";
import { readPlan } from "../../lib/plan.ts";
import { believe, type Belief } from "../../lib/study/known.ts";
import type { NextData, NextReading, Said } from "../../lib/study/next.ts";

const root = path.join(import.meta.dirname, "..", "..", "..");
const plan = readPlan(root);
export const all = placed(root, plan);
export const { backgrounds, paths } = courses(root, all);
const trees = [...new Set(all.map((r) => r.tree))];
export const d: NextData = {
  subjects: trees.map((id) => ({ id, title: id })),
  readings: all.map((r) => ({
    id: r.id,
    slug: r.id,
    href: `/read/${r.id}`,
    written: true,
    title: r.reading.question,
    plain: r.reading.question,
    inquiry: r.inquiry.id,
    role: r.reading.role,
    needs: r.needs,
    because: r.needs.map((j) => r.reading.needs[all[j].id] ?? ""),
    helps: all.flatMap((x, j) => (x.id in r.reading.helps ? [j] : [])),
    able: r.reading.able[0],
    tree: trees.indexOf(r.tree),
    opens: 0,
    minutes: 30,
    recall: false,
    questions: r.questions.map((q) => ({ id: (q.drill ?? q.check)!, guess: 0.2, needs: [] })),
    at: [0, 0],
  })) as NextReading[],
  further: [],
  inquiries: [...new Set(all.map((r) => r.inquiry))].map((q) => ({ id: q.id, title: q.title ?? q.question, question: q.question, answer: q.answer ?? "" })),
  ideas: paths,
  grounds: Object.keys(backgrounds).map((id) => ({ id, title: backgrounds[id] })),
  owner: Object.fromEntries(all.flatMap((r, i) => r.questions.flatMap((q) => (q.drill ? [[q.drill, i]] : [])))),
  devs: Object.fromEntries(all.flatMap((r, i) => (r.reading.exists ? [[r.reading.exists, i]] : []))),
  background: [],
};
export const now = 1.75e12;
export const said = (more: Partial<Said> = {}): Said => ({ v: 1, from: null, far: {}, focus: [], scope: null, lacks: [], began: null, ended: null, says: {}, later: {}, goal: null, way: null, grounds: [], set: {}, ...more });
/** A belief that is certain: these, and nothing else. */
export const sure = (has: (i: number) => boolean): Belief => ({ ...believe(d.readings, d.subjects.map(() => 0), [], 20), held: d.readings.map((_, i) => (has(i) ? 1 : 0)) });
export const at = (id: string) => d.readings.findIndex((r) => r.id === id);
