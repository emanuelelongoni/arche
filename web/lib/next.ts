// What the page `/next` needs of the plan and of library/placement, worked out when the site is built.
import { older } from "./developments";
import { askers, background, drillNeeds, drillOf } from "./drills";
import type { DrillView } from "./drill";
import { plan } from "./inquiries";
import { placed, steps, type Asked, type Placed } from "./placed";
import { inline, md, plainText } from "./render";
import { hasAtom, loadAtom, ROOT } from "./repo";
import { opens } from "./study/known";
import type { NextData, Placing } from "./study/next";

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

export const readingsAsked = () => all().map((r) => slug(r.id));
export const questionsOf = (reading: string) => all().find((r) => slug(r.id) === reading)?.questions.map(questionOf) ?? null;

export function nextData(): NextData {
  const readings = all();
  const opened = opens(readings);
  const places = tree(readings);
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
      const needs = [...new Set([...(q.drill ? drillNeeds(q.drill) : []), ...(q.needs ?? [])])];
      needs.forEach((n) => used.add(n));
      return { id: q.check ?? q.drill!, guess: guessOf(questionOf(q)), needs };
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
      opens: opened[i],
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
  const inquiries = [...new Map(readings.map((r) => [r.inquiry.id, r.inquiry.title ?? r.inquiry.question]))].map(([id, title]) => ({ id, title }));
  return { readings: list, further, inquiries, owner, devs, background: [...used].map((id) => ({ id, title: names[id].title })) };
}

/** What another page needs to tell what the reader has. */
export function placing(): Placing {
  const { readings, owner, devs } = nextData();
  return { readings: readings.map(({ id, needs, questions }) => ({ id, needs, questions })), owner, devs };
}

/** The first placed reading that shows each atom: as its own statement, or else beside it. */
function shown(): Map<string, number> {
  if (g.__archeShown) return g.__archeShown;
  const out = new Map<string, number>();
  for (const list of ["atoms", "shows"] as const) all().forEach((r, i) => r.reading[list].forEach((a) => !out.has(a) && out.set(a, i)));
  return (g.__archeShown = out);
}
/**
 * The readings, by their place, that show everything a proof needs. Null if it names nothing it needs, or something
 * that no placed reading shows: then nobody can say whether a reader is ready for it.
 */
export function restsOn(proof: string): number[] | null {
  const a = loadAtom(proof);
  const needs = new Set<string>();
  for (const r of a?.requires ?? []) {
    if (!r) continue;
    const of = loadAtom(r.atom)?.proves ?? r.atom;
    if (of !== a!.proves) needs.add(of);
  }
  const at = [...needs].map((n) => shown().get(n));
  return at.length && !at.includes(undefined) ? [...new Set(at as number[])] : null;
}

/**
 * Where the leaf of each reading stands, in a picture 1000 wide: the higher, the more has to come before it. Leaves
 * of one height are put near those they grow from.
 */
function tree(readings: Placed[]): [number, number][] {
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
    const gap = Math.min(150, 940 / row.length);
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
  const top = rows.length - 1;
  // Neighbours in a row do not stand on one line.
  return readings.map((_, i) => [Math.round(x[i]), Math.round(((top - level[i]) / top) * 640 + 40 + (rows[level[i]].indexOf(i) % 2 ? 11 : -11) * (rows[level[i]].length > 1 ? 1 : 0))]);
}
