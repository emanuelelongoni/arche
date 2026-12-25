// The way to what a reader wants to reach, drawn on their front page in a few stations.
import type { Belief } from "./known.ts";
import { wayTo, type NextData, type Said } from "./next.ts";

export interface Station {
  id: string;
  href: string;
  title: string;
  /** What it gives to the goal, if somebody has said so. */
  why?: string;
  state: "behind" | "now" | "ahead";
}
export interface Way {
  goal: { title: string; why?: string };
  stations: Station[];
}
const MOST = 7;
const HAD = 0.7;

/**
 * The inquiries on the way to the chosen one, each after those it needs. The last that are had stand behind the reader, then
 * comes the one that `next` belongs to, or else the first that is open, and the goal is always the last.
 */
export function wayOf(d: NextData, b: Belief, s: Pick<Said, "goal">, next?: number): Way | null {
  const goal = d.inquiries.find((q) => q.id === s.goal);
  if (!goal) return null;
  const of = new Map<string, number[]>();
  for (const i of [...wayTo(d, goal.id)].sort((x, y) => x - y)) of.set(d.readings[i].inquiry, [...(of.get(d.readings[i].inquiry) ?? []), i]);
  // In the list of readings whatever is needed stands earlier, so the last reading of each says where it belongs.
  const all = [...of].sort(([p, x], [q, y]) => Number(p === goal.id) - Number(q === goal.id) || x.at(-1)! - y.at(-1)!);
  const had = (l: number[]) => l.reduce((sum, i) => sum + b.held[i], 0) / l.length >= HAD;
  const here = next === undefined ? undefined : d.readings[next].inquiry;
  const now = all.find(([q]) => q === here) ?? all.find(([, l]) => !had(l));
  const behind = all.filter((x) => x !== now && had(x[1]) && x[0] !== goal.id);
  const ahead = all.filter((x) => x !== now && !behind.includes(x));
  const last = ahead.length ? [ahead.at(-1)!] : [];
  const room = MOST - last.length - (now ? 1 : 0);
  const back = behind.slice(-Math.min(2, room));
  const shown = [...back.map((x) => [x, "behind"] as const), ...(now ? [[now, "now"] as const] : []), ...[...ahead.slice(0, -1).slice(0, room - back.length), ...last].map((x) => [x, "ahead"] as const)];
  return {
    goal: { title: goal.title },
    stations: shown.map(([[id], state]) => ({ id, href: `/inquiry/${id}`, title: d.inquiries.find((q) => q.id === id)?.title ?? id, state })),
  };
}
