import { courseFor } from "../../lib/subjectKeys";
import { Way } from "./way.js";
import { makeJourney } from "./journey.js";
import { answers, said, say } from "../../lib/study/next";
import { EVERYTHING } from "../../lib/study/way";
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

// Both searches and Reference resolve the same destination. Only the
// planner uses the tree as its primary link. Other links open the text.
function destinations(D) {
  const paths = new Map();
  const courses = [];
  D.subjects.forEach(({ id, title }, t) => {
    if (!D.courses[t].length) return;
    const g = "subject-" + id;
    for (const [key, course] of courseFor) if (course === id) paths.set("/library#" + key, g);
    const href = "/way#to-" + g;
    paths.set(href, g);
    courses.push({ href, title, kind: "Subject" });
  });
  const subjects = [...paths];
  D.readings.forEach((r, i) => paths.set("/read/" + r.d, "reading-" + i));
  D.works.forEach((r, i) => paths.set(r.href,
    r.kind === "inquiry" ? "question-" + D.inquiries[r.q].id
    : r.kind === "subject" ? "subject-" + D.subjects[r.t].id
    : "page-" + (D.readings.length + i)));
  D.entries.forEach((e, i) => {
    if (D.families[e[7]][1] !== null) paths.set("/atom/" + e[0], "entry-" + i);
  });
  return { paths, courses, subjects };
}
let directory;
export async function searchJourney() {
  const [D, placement] = await library();
  const j = makeJourney(D, placement);
  const { paths, courses, subjects } = directory ??= destinations(D);
  const included = new Set();
  for (const id of j.S.goals) {
    const o = j.goal(id);
    for (const i of o.order) included.add(j.R[i].href);
  }
  for (const [href, id] of subjects) if (j.S.goals.includes(id)) included.add(href);
  return {
    included,
    courses,
    path(href) {
      const id = paths.get(href);
      if (!id) return null;
      if (id.startsWith("entry-")) {
        // Count directly from the packed index. Building thirty full trees
        // on every keystroke would make long searches unnecessarily slow.
        const e = D.entries[id.slice(6)];
        return { preview: "#atom-" + e[0], steps: Way.below(j.R, e[5]).size + e[6].length + 1 };
      }
      const goal = j.goal(id);
      if (!goal) return null;
      const preview = id.startsWith("reading-") ? "#text-" + href.slice(6)
        : id.startsWith("page-") ? "#work-" + href.slice(1)
        : "#to-" + id;
      return { preview, steps: goal.order.length };
    },
    canAdd({ href, kind }) {
      // A navigation link or an unwritten plan is never a reading step.
      return paths.has(href) || /^\/(?:atom|family|library)\//.test(href)
        || (href.startsWith("/read/") && kind.toLowerCase() === "reading");
    },
    toggle({ href, title, kind }, remove) {
      const g = paths.get(href);
      const id = g ? j.permanent(g) : "page:" + href;
      say((s) => {
        const ids = new Set([s.goal, ...(s.also ?? [])].filter(Boolean).map(j.canonical));
        const resting = (s.rest ?? []).map(j.canonical).filter((x) => x !== id);
        if (remove) {
          ids.delete(id);
          if (s.places) delete s.places[href];
        } else {
          ids.add(id);
          if (!g) (s.places ??= {})[href] = { title, kind };
        }
        ids.delete(EVERYTHING);
        // The first one leads the journey, so it has to be one that this build knows. What was just added is.
        const first = [...ids].find((x) => (x === id && !remove) || j.valid(x));
        ids.delete(first);
        const also = [...ids];
        s.goal = first ?? null;
        s.journey = s.goal;
        s.also = also;
        s.rest = also.length ? resting : [];
      });
      window.dispatchEvent(new Event("arche-journey-changed"));
    },
  };
}

/** Every step of the saved journey in its order, done or not: for `/next`, so that both pages propose the same. */
export async function steps() {
  const { R, itinerary } = makeJourney(...(await library()));
  return itinerary().map((i) => {
    const { id, href, h, about, m } = R[i];
    return { id, href, title: h, question: about ?? "", minutes: m };
  });
}

export async function resume(path) {
  const [D, placement] = await library();
  const journey = makeJourney(D, placement);
  const { S, R, has, goal, itinerary } = journey;
  if (!S.goals.length) return null;
  const readings = itinerary();
  // What the reader put off at /next waits here too, unless nothing else is left.
  const { later } = said();
  const open = readings.filter((i) => !has(i));
  const r = R[open.find((i) => !(later[R[i].id] > Date.now())) ?? open[0]];
  let step = null;
  if (path) {
    const texts = readings.map((i) => {
      const { id, href, p, kind, a } = R[i];
      return { id, title: p, href, kind, aim: a };
    });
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
  };
}
