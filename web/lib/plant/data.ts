// The plant's data, from the maps, the developments and the atoms. Server only.
import { loadAtom } from "../repo";
import { between, inquiries } from "../inquiries";
import { developments } from "../developments";
import { inline, labelHtml, plainTitle } from "../render";
import type { AtomIn, PlantIn } from "./layout";

const NEEDS = ["proves", "refutes", "solves"] as const;
const BELONGS = ["example-of", "non-example-of", "contrasts-with", "illuminates"];

function atomsOf(dev: string): AtomIn[] {
  const ids = developments().get(dev)?.shows ?? [];
  const at = new Map(ids.map((id, i) => [id, i]));
  return ids.map((id) => {
    const a = loadAtom(id);
    const needs = new Set<number>();
    const add = (x: string | undefined) => {
      const j = x === undefined || x === id ? undefined : at.get(x);
      if (j !== undefined) needs.add(j);
    };
    for (const r of a?.requires ?? []) add(r?.atom);
    for (const r of a?.relations ?? []) if (r?.relation === "uses") add(r.target);
    // A proof stands on its statement and a witness on the claim it refutes.
    for (const k of NEEDS) add(a?.[k]);
    // What it belongs to: named outright, or else by the relation that says so.
    const own = a?.proves ?? a?.refutes ?? a?.solves ?? BELONGS.flatMap((k) => (a?.relations ?? []).filter((r) => r?.relation === k && r.target !== id && at.has(r.target)))[0]?.target;
    return { id, kind: a?.kind ?? "atom", title: labelHtml(id).replace(/<span class="katex-mathml">.*?<\/math><\/span>/g, ""), name: plainTitle(id), needs: [...needs], on: (own === undefined ? null : at.get(own)) ?? null };
  });
}

export function plantData(): PlantIn {
  return {
    inquiries: inquiries().map((q) => ({
      name: q.name,
      title: q.title,
      question: q.question,
      edges: q.edges.map(({ from, to, optional }) => ({ from, to, optional })),
      members: q.members.map((m) => ({
        handle: m.handle,
        question: m.dev ? (developments().get(m.dev)?.title ?? m.handle) : inline(m.question),
        role: m.role,
        dev: m.dev,
        atoms: m.dev ? atomsOf(m.dev) : [],
      })),
    })),
    between,
  };
}
