// The plant's data, from the plan, the developments and the atoms. Server only.
import { loadAtom } from "../repo";
import { needsOf } from "../gather";
import { designed, links, pageOf, trees, type Link, type Member } from "../inquiries";
import { developments } from "../developments";
import { inline, labelHtml, plainText, plainTitle } from "../render";
import { INTO_READINGS, type AtomIn, type PlantIn } from "./layout";

const BELONGS = ["example-of", "non-example-of", "contrasts-with", "illuminates"];

const noLinks = (html: string) => html.replace(/<\/?a\b[^>]*>/g, "");
const light = (html: string) => html.replace(/<span class="katex-mathml">.*?<\/math><\/span>/g, "");

/** From afar a reading is only as large as the number of its atoms, so nothing else is sent to the browser. */
function atomsOf(ids: string[]): AtomIn[] | number {
  if (!INTO_READINGS) return ids.length;
  const at = new Map(ids.map((id, i) => [id, i]));
  return ids.map((id) => {
    const a = loadAtom(id);
    const needs = needsOf(id).flatMap((x) => at.get(x) ?? []);
    // What it belongs to: named outright, or else by the relation that says so.
    const own = a?.proves ?? a?.refutes ?? a?.solves ?? BELONGS.flatMap((k) => (a?.relations ?? []).filter((r) => r?.relation === k && r.target !== id && at.has(r.target)))[0]?.target;
    return { id, kind: a?.kind ?? "atom", title: light(labelHtml(id)), name: plainTitle(id), needs, on: (own === undefined ? null : at.get(own)) ?? null };
  });
}

const question = (m: Member) => (m.dev ? (developments().get(m.dev)?.title ?? m.handle) : plainText(m.question));

/** What joins two trees, one strand for two inquiries. If either cannot be read without the other, that is what the strand says. */
function across(): PlantIn["across"] {
  const strands = new Map<string, Link[]>();
  for (const l of links()) {
    if (l.from.tree === l.to.tree || !l.from.designed || !l.to.designed) continue;
    const pair = `${l.from.name} ${l.to.name}`;
    strands.set(pair, [...(strands.get(pair) ?? []), l]);
  }
  return [...strands.values()].map((all) => {
    const needs = all.filter((l) => l.kind === "need");
    const told = needs.length ? needs : all;
    const reason = [...new Set(told.map((l) => l.reason))].join(" ");
    return { from: told[0].from.name, to: told[0].to.name, kind: needs.length ? "need" : "comparison", reason: noLinks(light(inline(reason))), spoken: plainText(reason) };
  });
}

export function plantData(): PlantIn {
  return {
    trees: trees().map((t) => ({ name: t.id, title: t.title, chapters: { href: `/plan/${t.id}`, label: `All of ${t.title.toLowerCase()}` } })),
    inquiries: designed().map((q) => ({
      tree: q.tree,
      place: q.place,
      name: q.name,
      title: q.title,
      question: plainText(q.question),
      edges: q.edges.map(({ from, to, optional }) => ({ from, to, optional })),
      members: q.members.map((m) => ({
        handle: m.handle,
        question: question(m),
        role: m.role,
        dev: pageOf(m),
        gathered: !!m.gathered,
        atoms: atomsOf(m.dev ? (developments().get(m.dev)?.shows ?? []) : (m.gathered?.shows ?? [])),
      })),
    })),
    between: links()
      .filter((l) => l.kind === "need" && l.from.designed && l.from.tree === l.to.tree)
      .map((l) => ({ from: l.from.name, needs: l.start.handle, to: l.to.name, for: l.end.handle })),
    across: across(),
  };
}
