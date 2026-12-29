import { makeJourney } from "./journey.js";
import { answers, said } from "../../lib/study/next";
import { data } from "../../components/study/readings";

// Share the catalogue between the planner, the account panel and the text controls.
// The reader's own state is always read afresh, including after a device sync.
let catalogue;
export function library(progress) {
  catalogue ??= fetch("/way-data.json").then(async (r) => {
    if (!r.ok) throw Error("Library unavailable");
    if (!progress || !r.body) return r.json();
    const rd = r.body.getReader(), bits = [];
    let k = 0;
    for (;;) {
      const { done, value } = await rd.read();
      if (done) break;
      bits.push(value);
      k += value.length;
      progress(Math.round(k / 1024));
    }
    return JSON.parse(await new Blob(bits).text());
  }).catch((e) => {
    catalogue = null;
    throw e;
  });
  const s = said();
  return Promise.all([catalogue, answers().length || s.far || s.from !== null ? data().catch(() => null) : null]);
}

export async function resume(path) {
  const [D, placement] = await library();
  const journey = makeJourney(D, placement);
  const { S, has, goal, itinerary } = journey;
  if (!S.goals.length) return null;
  const { readings, entries } = itinerary();
  const r = D.readings[readings.find((i) => !has(i))];
  const entry = r ? null : D.entries[entries.find((k) => !S.met.has(k))];
  let step = null;
  if (path) {
    const texts = [
      ...readings.map((i) => {
        const { id, d, p, a } = D.readings[i];
        return { id, title: p, href: "/read/" + d, aim: a };
      }),
      ...entries.map((i) => {
        const [id, title] = D.entries[i];
        return { id, title, href: "/atom/" + id };
      }),
    ];
    const i = texts.findIndex((x) => x.href === path);
    if (i !== -1) step = { id: texts[i].id, aim: texts[i].aim, number: i + 1, total: texts.length, previous: texts[i - 1], next: texts[i + 1] };
  }
  return {
    step,
    // Fetch the drawing code only if the reader opens the account panel.
    async mountTree(host, signal) {
      const { mountPanel } = await import("./panel.js");
      if (!signal.aborted) mountPanel(host, D, journey, signal);
    },
    goals: S.goals.map((g) => {
      const o = goal(g);
      return { title: o.h, rest: S.rest.includes(g), total: o.order.length, done: o.order.filter(has).length };
    }),
    one: S.one,
    reading: r ? { title: r.h, href: "/read/" + r.d, minutes: r.m } : null,
    entry: entry ? { title: entry[1], href: "/atom/" + entry[0] } : null,
  };
}
