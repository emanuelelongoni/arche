// What the page `/next` needs of the plan and of library/placement, worked out when the site is built.
import { developments, older } from "./developments";
import { askers, background, drillMarks, drillOf, drillsOf } from "./drills";
import type { DrillView } from "./drill";
import { plan } from "./inquiries";
import { works } from "./works";
import { courses, placed, steps, type Asked, type Placed } from "./placed";
import { atomBody, inline, md, plainText, plainTitle } from "./render";
import { hasAtom, incoming, loadAtom, ROOT } from "./repo";
import { fromMemory } from "./review/exercise";
import { opens } from "./study/known";
import type { Asks, NextData, Placing, Rests } from "./study/next";

const g = globalThis as typeof globalThis & { __archePlaced?: Placed[]; __archeShown?: Map<string, number> };
const all = () => (g.__archePlaced ??= placed(ROOT, plan()));
/** The address of the questions of a reading, which has no slash. */
const slug = (id: string) => id.replace("/", ".");

function questionOf(q: Asked): DrillView {
  const item = q.check ? older(q.check)?.item : { type: "drill" as const, drill: drillOf(q.drill!) };
  if (item?.type !== "drill" || !item.drill) throw new Error(`library/placement: ${q.check ?? q.drill} cannot be asked`);
  return q.say ? { ...item.drill, question: md(q.say) + item.drill.question } : item.drill;
}

/** The chance to be right without knowing it. Somebody who does not know is seldom without any idea. */
function guessOf(d: DrillView): number {
  if (d.form === "yesno") return 0.5;
  if (d.form === "numbers" || d.many) return 0.12;
  return 1 / (d.options?.length ?? 4);
}

/** The written readings that stand on this one, directly or through others. */
export function standOn(dev: string): Set<string> {
  const out = new Set<number>();
  // Whatever a reading needs stands before it.
  all().forEach((r, i) => r.needs.some((j) => out.has(j) || all()[j].reading.exists === dev) && out.add(i));
  return new Set([...out].flatMap((i) => all()[i].reading.exists ?? []));
}

export const readingsAsked = () => all().map((r) => slug(r.id));
/** So many statements of a reading are asked for from memory, in turn. */
const FROM_MEMORY = 3;
/** Everything that may be asked about a reading: in an assessment, when one comes back to it, and from memory. */
export function questionsOf(reading: string): Asks | null {
  const r = all().find((x) => slug(x.id) === reading);
  if (!r) return null;
  const ask = r.questions.map(questionOf);
  const owners = [r.reading.exists, ...r.reading.atoms].filter((x) => x !== undefined);
  const drills = [...new Set(owners.flatMap((o) => drillsOf(o).ids))].filter((id) => !ask.some((q) => q.id === id));
  const marked = r.questions.map((q) => {
    const m = drillMarks(q.check ?? q.drill!);
    return { id: q.check ?? q.drill!, ...m, needs: [...new Set([...m.needs, ...(q.needs ?? [])])] };
  });
  return {
    drills: [...ask, ...drills.map((id) => drillOf(id)!)],
    pool: [...marked, ...drills.map((id) => ({ id, ...drillMarks(id) }))],
    recall: r.reading.atoms
      .filter((a) => fromMemory(a))
      .slice(0, FROM_MEMORY)
      .map((a) => ({
        atom: a,
        plain: plainTitle(a),
        question: md(fromMemory(a)!.question),
        statement: atomBody(loadAtom(a)!.body),
        proof: atomBody(loadAtom(incoming(a).proofs[0])!.body),
      })),
  };
}

/** The first sentences of an answer, as many as fit in about three lines. */
function short(answer: string): string {
  const all = answer.replace(/\s+/g, " ").trim().split(/(?<=[.?!]) (?=[A-Z$"“])/);
  let out = all[0];
  for (const s of all.slice(1)) {
    if (out.length + s.length > 230) break;
    out += ` ${s}`;
  }
  return out;
}

const words = (s: string) => s.split(/\s+/).length;
/** Minutes for a reading, to the next five: its words at the pace of mathematics, and its exercises. */
function minutesOf(r: Placed): number {
  const dev = r.reading.exists ? developments().get(r.reading.exists) : null;
  const text = dev ? dev.source : r.reading.atoms.flatMap((a) => [a, ...incoming(a).proofs.slice(0, 1)]).map((a) => loadAtom(a)?.body ?? "").join(" ");
  return Math.min(60, Math.max(10, Math.round((words(text) / 110 + (dev ? 1.5 * drillsOf(dev.id).shown : 0)) / 5) * 5));
}

export function nextData(): NextData {
  const readings = all();
  const opened = opens(readings.map(({ id, needs }) => ({ id, needs })));
  const subjects = plan()
    .trees.filter((t) => readings.some((r) => r.tree === t.id))
    .map(({ id, title }) => ({ id, title }));
  // One picture for each subject.
  const places: [number, number][] = [];
  for (const { id } of subjects) {
    const own = readings.flatMap((r, i) => (r.tree === id ? [i] : []));
    tree(own.map((i) => ({ needs: readings[i].needs.flatMap((j) => (own.includes(j) ? [own.indexOf(j)] : [])) }))).forEach((at, k) => (places[own[k]] = at));
  }
  const owner: Record<string, number> = {};
  const devs: Record<string, number> = {};
  readings.forEach((r, i) => {
    if (r.reading.exists) devs[r.reading.exists] = i;
    for (const q of r.questions) if (q.drill) owner[q.drill] = i;
    for (const a of r.reading.atoms) devs[a] ??= i;
  });
  for (const [family, by] of Object.entries(askers())) if (by in devs) owner[family] = devs[by];
  const names = background();
  const used = new Set<string>();
  const list = readings.map((r, i) => {
    const questions = r.questions.map((q) => {
      const m = drillMarks(q.check ?? q.drill!);
      const needs = [...new Set([...m.needs, ...(q.needs ?? [])])];
      needs.forEach((n) => used.add(n));
      return { id: q.check ?? q.drill!, guess: guessOf(questionOf(q)), needs, hard: m.hard };
    });
    return {
      id: r.id,
      slug: slug(r.id),
      href: `/read/${r.reading.exists ?? slug(r.id)}`,
      written: !!r.reading.exists,
      title: inline(r.reading.question),
      plain: plainText(r.reading.question),
      inquiry: r.inquiry.id,
      role: r.reading.role,
      needs: r.needs,
      because: r.needs.map((j) => inline(r.reading.needs[readings[j].id] ?? "")),
      helps: readings.flatMap((x, j) => (x.id in r.reading.helps ? [j] : [])),
      able: r.reading.able[0] && inline(r.reading.able[0]),
      tree: subjects.findIndex((t) => t.id === r.tree),
      opens: opened[i],
      minutes: minutesOf(r),
      recall: !!r.reading.exists && r.reading.atoms.some((a) => fromMemory(a)),
      questions,
      at: places[i],
    };
  });
  const written = new Map<string, string | undefined>(plan().trees.flatMap((t) => t.treatises.flatMap((x) => x.inquiries.flatMap((q) => q.readings.map((r) => [`${q.id}/${r.id}`, r.exists] as const)))));
  const further = steps(ROOT, plan(), readings).map(({ to, ask, why, ...s }) => {
    s.needs.forEach((n) => used.add(n));
    if (to.includes("/") ? !written.has(to) : !hasAtom(to)) throw new Error(`library/placement/steps: there is no ${to}`);
    return { ...s, id: to, href: to.includes("/") ? `/read/${written.get(to) ?? slug(to)}` : `/atom/${to}`, title: inline(ask), why: inline(why) };
  });
  const inquiries = [...new Map(readings.map((r) => [r.inquiry.id, r.inquiry]))].map(([id, q]) => ({ id, title: q.title ?? q.question, question: inline(q.question), answer: inline(short(q.answer ?? "")) }));
  const { backgrounds, paths } = courses(ROOT, readings);
  const ideas = paths.map((p) => ({
    ...p,
    question: inline(p.question),
    about: inline(p.about),
    for: Object.fromEntries(Object.entries(p.for).map(([k, v]) => [k, inline(v)])),
    stations: p.stations.map((s) => ({ ...s, title: inline(s.title), why: inline(s.why) })),
  }));
  const grounds = Object.entries(backgrounds).map(([id, title]) => ({ id, title }));
  const own = new Map<string, number[]>();
  readings.forEach((r, i) => own.set(r.inquiry.id, [...(own.get(r.inquiry.id) ?? []), i]));
  return { works: works(devs, own), subjects, readings: list, further, inquiries, ideas, grounds, owner, devs, background: [...used].map((id) => ({ id, title: names[id].title })) };
}

/** What another page needs to tell what the reader has. */
export function placing(): Placing {
  const { subjects, readings, owner, devs } = nextData();
  return { subjects, readings: readings.map(({ id, needs, tree, questions }) => ({ id, needs, tree, questions })), owner, devs };
}

/** The first placed reading that shows each atom: as its own statement, or else beside it. */
export function shown(): Map<string, number> {
  if (g.__archeShown) return g.__archeShown;
  const out = new Map<string, number>();
  for (const list of ["atoms", "shows"] as const) all().forEach((r, i) => r.reading[list].forEach((a) => !out.has(a) && out.set(a, i)));
  return (g.__archeShown = out);
}
/** What a proof needs: the places of the readings that show it, and how many statements no placed reading shows. Null without any of the first. */
export function restsOn(proof: string): Rests | null {
  const a = loadAtom(proof);
  const needs = new Set((a?.requires ?? []).flatMap((r) => (r ? [loadAtom(r.atom)?.proves ?? r.atom] : [])));
  needs.delete(a?.proves ?? "");
  const at = [...needs].map((n) => shown().get(n));
  const on = [...new Set(at.filter((i) => i !== undefined))];
  return on.length ? { on, unseen: at.filter((i) => i === undefined).length } : null;
}

/**
 * Where the leaf of each reading stands, in a picture 1000 wide: the higher, the more has to come before it. Leaves
 * of one height are put near those they grow from.
 */
function tree(readings: { needs: number[] }[]): [number, number][] {
  const level: number[] = [];
  readings.forEach((r, i) => (level[i] = r.needs.length ? 1 + Math.max(...r.needs.map((j) => level[j])) : 0));
  const rows: number[][] = [];
  level.forEach((l, i) => (rows[l] ??= []).push(i));
  const x: number[] = readings.map(() => 500);
  const above = readings.map((_, i) => readings.flatMap((r, k) => (r.needs.includes(i) ? [k] : [])));
  const mean = (l: number[]) => l.reduce((a, b) => a + b, 0) / l.length;
  const spread = (row: number[]) => {
    // Kept in order and a leaf's breadth apart, as near as may be to where they want to be.
    row.sort((a, b) => x[a] - x[b]);
    const gap = Math.min(150, 920 / Math.max(1, row.length - 1));
    for (let turn = 0; turn < 40; turn++)
      row.forEach((i, k) => {
        if (!k) return;
        const near = gap - (x[i] - x[row[k - 1]]);
        if (near > 0) {
          x[i] += near / 2;
          x[row[k - 1]] -= near / 2;
        }
      });
    const over = Math.max(0, 40 - x[row[0]]) - Math.max(0, x[row.at(-1)!] - 960);
    for (const i of row) x[i] = Math.min(960, Math.max(40, x[i] + over));
  };
  rows.forEach((row) => row.forEach((i, k) => (x[i] = 500 + (k - (row.length - 1) / 2) * 150)));
  for (let turn = 0; turn < 24; turn++) {
    const up = turn % 2 === 0;
    for (const row of up ? rows : [...rows].reverse()) {
      for (const i of row) {
        const near = up ? readings[i].needs : above[i];
        if (near.length) x[i] = 0.35 * x[i] + 0.65 * mean(near.map((j) => x[j]));
      }
      spread(row);
    }
  }
  // The whole breadth is used, as far as leaves do not come to stand too far apart.
  const [left, right] = [Math.min(...x), Math.max(...x)];
  const wide = Math.min(2, 880 / Math.max(1, right - left));
  x.forEach((v, i) => (x[i] = 500 + (v - (left + right) / 2) * Math.max(1, wide)));
  const top = rows.length - 1;
  // Neighbours in a row do not stand on one line.
  return readings.map((_, i) => [Math.round(x[i]), Math.round(((top - level[i]) / Math.max(1, top)) * 640 + 40 + (rows[level[i]].indexOf(i) % 2 ? 11 : -11) * (rows[level[i]].length > 1 ? 1 : 0))]);
}
