// The end of the way to one entry of the library: the readings that lead to it, and the entries behind them that no reading
// shows. One entry has so few of them that this is worked out when somebody asks, and not for the whole library at once.
import { shown } from "./next";
import { labelHtml, inline, plainTitle } from "./render";
import { home, incoming, loadAtom } from "./repo";
import type { Ending, Entry } from "./study/way";

const words = (s: string) => s.split(/\s+/).length;

export function endingOf(id: string): Ending | null {
  const goal = home(id);
  if (!goal) return null;
  const last: Entry[] = [];
  const at = new Map<string, number>();
  const begun = new Set<string>();
  const go = (id: string) => {
    begun.add(id);
    const entry = loadAtom(id)!;
    // As on its page, where the first proof stands before the others.
    const proof = incoming(id).proofs.slice(0, 1).flatMap((p) => loadAtom(p) ?? []);
    const on = new Set<number>();
    const needs = new Map<number, string>();
    for (const r of [entry, ...proof].flatMap((a) => a.requires ?? [])) {
      const to = r && home(r.atom);
      if (!to || to === id) continue;
      const reading = shown().get(to);
      if (reading !== undefined) {
        on.add(reading);
        continue;
      }
      if (!begun.has(to)) go(to);
      // Missing if two entries rest on each other: then one of them has to come first.
      const k = at.get(to);
      if (k !== undefined && !needs.has(k)) needs.set(k, inline(r.reason ?? ""));
    }
    at.set(id, last.length);
    last.push({
      id,
      href: `/atom/${id}`,
      kind: entry.kind,
      title: labelHtml(id),
      plain: plainTitle(id),
      minutes: Math.max(2, Math.round(words([entry, ...proof].map((a) => a.body).join(" ")) / 110)),
      on: [...on],
      needs: [...needs].map(([to, why]) => ({ to, why })),
      ...([entry, ...proof].some((a) => !a.requires) && { open: true as const }),
    });
  };
  const reading = shown().get(goal);
  if (reading === undefined) go(goal);
  return { id: goal, title: labelHtml(goal), plain: plainTitle(goal), on: reading === undefined ? [...new Set(last.flatMap((e) => e.on))] : [reading], last };
}
