"use client";

import { plannedBy, said, type NextData } from "../../lib/study/next";

let fetched: Promise<NextData> | null = null;
/** Everything about the readings, fetched once. A failure is forgotten. */
const base = () => {
  fetched ??= fetch("/next/data").then((x) => {
    if (!x.ok) throw new Error(`${x.status}`);
    return x.json() as Promise<NextData>;
  });
  fetched.catch(() => (fetched = null));
  return fetched;
};
/**
 * The same with what these aims need. The way to an entry of the library (`atom:<entry>`) is known only after this, so it
 * comes before such an aim is shown or set. An entry that does not exist is left out, and then there is no such aim.
 */
export async function data(...goals: (string | null)[]): Promise<NextData> {
  const d = await base();
  const wanted = goals.flatMap((g) => (g?.startsWith("atom:") && !d.endings?.[g.slice(5)] ? [g.slice(5)] : []));
  await Promise.all(
    wanted.map(async (id) => {
      const x = await fetch(`/next/to/${encodeURIComponent(id)}`);
      if (x.ok) (d.endings ??= {})[id] = await x.json();
      else if (x.status !== 404) throw new Error(`${x.status}`);
    }),
  );
  const s = said();
  if (goals.length && s.goal && s.journey === s.goal && d.journey?.of !== plannedBy(s)) {
    const of = plannedBy(s);
    const at = new Map(d.readings.map((r, i) => [r.id, i]));
    try {
      const steps = await (await import("../../app/way/resume")).steps();
      if (steps.length) d.journey = { of, steps: steps.map((x) => at.get(x.id) ?? x) };
    } catch {
      // Without it the goals still take turns, only perhaps in another order than at /way.
    }
  }
  return d;
}
