// A development that is planned and not written, but whose atoms are in the library: which they are,
// and in what order they can be read.
import { resolve } from "./chapters";
import type { Asked, MapMember } from "./maps";
import { hasAtom, incoming, loadAtom } from "./repo";

export interface Gathered {
  id: string;
  /** The question of the map, as Markdown. */
  title: string;
  purpose: string;
  assumes: string[];
  /** Atoms and problems, each after what it needs. Solutions stand with their problems and are not listed. */
  shows: string[];
  /** How many atoms the map asks for that are not in the library. */
  missing: number;
}

/** What an atom needs: what it requires or uses, and the statement, claim or problem it belongs to. */
export function needsOf(id: string): string[] {
  const a = loadAtom(id);
  if (!a) return [];
  const own = [a.proves, a.refutes, a.solves].filter((x) => x !== undefined);
  const uses = (a.relations ?? []).flatMap((r) => (r?.relation === "uses" ? [r.target] : []));
  return [...new Set([...(a.requires ?? []).flatMap((r) => (r?.atom ? [r.atom] : [])), ...uses, ...own])].filter((x) => x !== id);
}

export function gather(m: MapMember, asked: Asked[]): Gathered | null {
  const wanted = asked.filter((a) => a.for.includes(m.handle));
  const found: string[] = [];
  const add = (id: string) => {
    if (found.includes(id)) return;
    found.push(id);
    const near = incoming(id);
    for (const x of [...near.proofs, ...near.witnesses, ...near.solutions]) add(x);
  };
  for (const name of m.names) resolve(name).forEach(add);
  for (const a of wanted) if (hasAtom(a.id)) add(a.id);
  if (!found.length || !m.proposed) return null;
  const shows = found.filter((id) => loadAtom(id)?.kind !== "solution");
  return { id: m.proposed, title: m.question, purpose: m.purpose, assumes: m.assumes.filter((x) => hasAtom(x) && !shows.includes(x)), shows: inOrder(shows), missing: wanted.filter((a) => !hasAtom(a.id)).length };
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
