import { makeJourney } from "./journey.js";
import { answers, said, say } from "../../lib/study/next";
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

// Opening a search result never mutates a journey. Only the adjacent
// plus does. Use the existing goal for a reading or inquiry, and preserve
// the precise page for everything else, including individual proofs.
export async function searchJourney() {
  const [D, placement] = await library();
  const j = makeJourney(D, placement);
  const included = new Set();
  for (const id of j.S.goals) {
    const o = j.goal(id);
    for (const i of o.order) included.add(j.R[i].href);
    for (const i of j.finalSteps(o)) included.add("/atom/" + D.entries[i][0]);
  }
  return {
    included,
    toggle({ href, title, kind }, remove) {
      const i = j.R.findIndex((r) => r.href === href);
      const r = j.R[i];
      const id = r?.kind === "reading" && r.d ? "read:" + r.id
        : r?.kind === "inquiry" && D.inquiries[r.q] ? D.inquiries[r.q].id : "page:" + href;
      say((s) => {
        const ids = new Set([s.goal, ...(s.also ?? [])].filter(Boolean));
        if (remove) {
          ids.delete(id);
          if (s.places) delete s.places[href];
          s.rest = ids.size < 2 ? [] : s.rest?.filter((g) => g !== id);
        } else {
          ids.add(id);
          if (i < 0 || i >= D.readings.length + D.works.length) (s.places ??= {})[href] = { title, kind };
        }
        const [first, ...also] = ids;
        s.goal = first ?? null;
        s.journey = s.goal;
        s.also = also;
      });
      window.dispatchEvent(new Event("arche-journey-changed"));
    },
  };
}

export async function resume(path) {
  const [D, placement] = await library();
  const journey = makeJourney(D, placement);
  const { S, R, has, goal, itinerary } = journey;
  if (!S.goals.length) return null;
  const { readings, entries } = itinerary();
  const r = R[readings.find((i) => !has(i))];
  const entry = r ? null : D.entries[entries.find((k) => !S.met.has(k))];
  let step = null;
  if (path) {
    const texts = [
      ...readings.map((i) => {
        const { id, href, p, kind, a } = R[i];
        return { id, title: p, href, kind, aim: a };
      }),
      ...entries.map((i) => {
        const [id, title] = D.entries[i];
        return { id, title, href: "/atom/" + id, kind: "entry" };
      }),
    ];
    const exact = texts.findIndex((x) => x.href === path + location.hash);
    const i = exact !== -1 ? exact : texts.findIndex((x) => x.href === path);
    if (i !== -1) step = { id: texts[i].id, subject: D.subjects[R[readings[i]]?.t]?.id, aim: texts[i].aim, number: i + 1, total: texts.length, previous: texts[i - 1], next: texts[i + 1] };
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
    reading: r ? { title: r.h, href: r.href, kind: r.kind, minutes: r.m } : null,
    entry: entry ? { title: entry[1], href: "/atom/" + entry[0] } : null,
  };
}
