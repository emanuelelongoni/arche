// The plant's data, from the maps, the developments and the atoms. Server only.
import { loadAtom } from "../repo";
import { needsOf } from "../gather";
import { across, between, inquiries, pageOf, trees, type Member } from "../inquiries";
import { developments } from "../developments";
import { reasonOf } from "../reason";
import { inline, labelHtml, plainText, plainTitle } from "../render";
import type { AtomIn, PlantIn, TreeIn } from "./layout";

const BELONGS = ["example-of", "non-example-of", "contrasts-with", "illuminates"];

const noLinks = (html: string) => html.replace(/<\/?a\b[^>]*>/g, "");
const light = (html: string) => html.replace(/<span class="katex-mathml">.*?<\/math><\/span>/g, "");

function atomsOf(ids: string[]): AtomIn[] {
  const at = new Map(ids.map((id, i) => [id, i]));
  return ids.map((id) => {
    const a = loadAtom(id);
    const needs = needsOf(id).flatMap((x) => at.get(x) ?? []);
    // What it belongs to: named outright, or else by the relation that says so.
    const own = a?.proves ?? a?.refutes ?? a?.solves ?? BELONGS.flatMap((k) => (a?.relations ?? []).filter((r) => r?.relation === k && r.target !== id && at.has(r.target)))[0]?.target;
    return { id, kind: a?.kind ?? "atom", title: light(labelHtml(id)), name: plainTitle(id), needs, on: (own === undefined ? null : at.get(own)) ?? null };
  });
}

function treeOf(t: (typeof trees)[number]): TreeIn {
  const mine = inquiries().filter((q) => q.tree === t.name);
  const members = mine.flatMap((q) => q.members);
  const written = members.filter((m) => m.dev).length;
  const gathered = members.filter((m) => m.gathered).length;
  return {
    name: t.name,
    title: t.title,
    line: `${written} development${written === 1 ? "" : "s"} written${gathered ? `, ${gathered} gathered` : ""}`,
    chapters: t.chapters ? { href: `/library/${t.name}`, label: `${t.title} by chapter` } : null,
  };
}

const question = (m: Member) => (m.dev ? (developments().get(m.dev)?.title ?? m.handle) : plainText(m.question));

export function plantData(): PlantIn {
  return {
    trees: trees.map(treeOf),
    inquiries: inquiries().map((q) => ({
      tree: q.tree,
      place: q.place,
      name: q.name,
      title: q.title,
      question: q.question,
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
    between: between().map(({ from, needs, to, for: f }) => ({ from, needs, to, for: f })),
    across: across().map((l) => ({ from: l.from, to: l.to, kind: l.kind, reason: noLinks(light(inline(reasonOf(l)))), spoken: plainText(reasonOf(l)) })),
  };
}
