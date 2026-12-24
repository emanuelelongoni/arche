// A reading that is designed and not written, but whose atoms are in the library: which they are,
// and in what order they can be read.
import type { PlanReading } from "./plan";
import { hasAtom, incoming, loadAtom } from "./repo";

export interface Gathered {
  id: string;
  /** Its question, as Markdown. */
  title: string;
  answer: string;
  opening: string;
  /** Atoms and problems, each after what it needs. Solutions stand with their problems and are not listed. Put in order when first asked for: that reads them all. */
  readonly shows: string[];
  /** Whether it shows an atom. Reads nothing. */
  has(atom: string): boolean;
}

/** What an atom needs: what it requires or uses, and the statement, claim or problem it belongs to. */
export function needsOf(id: string): string[] {
  const a = loadAtom(id);
  if (!a) return [];
  const own = [a.proves, a.refutes, a.solves].filter((x) => x !== undefined);
  const uses = (a.relations ?? []).flatMap((r) => (r?.relation === "uses" ? [r.target] : []));
  return [...new Set([...(a.requires ?? []).flatMap((r) => (r?.atom ? [r.atom] : [])), ...uses, ...own])].filter((x) => x !== id);
}

export function gather(id: string, r: PlanReading): Gathered | null {
  const found: string[] = [];
  const add = (a: string) => {
    if (found.includes(a) || !hasAtom(a)) return;
    found.push(a);
    incoming(a).witnesses.forEach(add);
  };
  // The statements with the proofs the design chose. A statement for which it chose none brings all it has.
  for (const a of [...r.atoms, ...r.shows]) add(a);
  for (const a of r.atoms) if (hasAtom(a) && !incoming(a).proofs.some((p) => r.shows.includes(p))) incoming(a).proofs.forEach(add);
  if (!found.length) return null;
  let order: string[] | undefined;
  return {
    id,
    title: r.question,
    answer: r.answer ?? "",
    opening: r.opening ?? "",
    get shows() {
      return (order ??= inOrder(found));
    },
    has: (atom) => found.includes(atom),
  };
}

/**
 * Each atom after what it needs. Among those that can come next, the one whose statement came
 * first: so a proof follows its statement at once, unless it waits for something else.
 */
function inOrder(ids: string[]): string[] {
  const at = new Map(ids.map((id, i) => [id, i]));
  const head = (id: string): number => {
    const a = loadAtom(id);
    const on = a?.proves ?? a?.refutes;
    return on !== undefined && at.has(on) ? head(on) : at.get(id)!;
  };
  const left = ids.map((id) => ({ id, head: head(id), needs: needsOf(id).filter((x) => at.has(x)) })).sort((a, b) => a.head - b.head || at.get(a.id)! - at.get(b.id)!);
  const out: string[] = [];
  while (left.length) {
    // In a circle of needs the first named comes first.
    const i = Math.max(0, left.findIndex((x) => x.needs.every((n) => out.includes(n))));
    out.push(left.splice(i, 1)[0].id);
  }
  return out;
}
