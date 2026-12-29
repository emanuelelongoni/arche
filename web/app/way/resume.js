import { makeJourney } from "./journey.js";
import { answers, said } from "../../lib/study/next";
import { data } from "../../components/study/readings";

let catalogue;
export async function resume() {
  const s = said();
  catalogue ??= fetch("/way-data.json").then((r) => {
    if (!r.ok) throw Error("Library unavailable");
    return r.json();
  }).catch((e) => {
    catalogue = null;
    throw e;
  });
  const [D, placement] = await Promise.all([catalogue, answers().length || s.far || s.from !== null ? data().catch(() => null) : null]);
  const { S, has, goal, plan, pending } = makeJourney(D, placement);
  if (!S.goals.length) return null;
  const active = S.goals.filter((g) => !S.rest.includes(g)).map(goal);
  const i = S.goals.length === 1 ? active[0].order.find((j) => !has(j)) : plan().order[0];
  const r = D.readings[i];
  const entry = r ? null : D.entries[active.flatMap(pending)[0]];
  return {
    goals: S.goals.map((g) => {
      const o = goal(g);
      return { title: o.h, rest: S.rest.includes(g), total: o.order.length, done: o.order.filter(has).length };
    }),
    one: S.one,
    reading: r ? { title: r.h, href: "/read/" + r.d, minutes: r.m } : null,
    entry: entry ? { title: entry[1], href: "/atom/" + entry[0] } : null,
  };
}
