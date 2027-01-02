import { courseFor, onSite } from "../../lib/subjectKeys";
import { Way } from "./way.js";
import { Plan } from "./plan.js";
import { EVERYTHING, wayOf } from "../../lib/study/way";
import { said, say, answers, beliefOf, walked } from "../../lib/study/next";

// The map, home and What next use one order and one account record.
export function makeJourney(D, placement) {
  const R = D.readings.map((r) => ({ ...r, href: "/read/" + r.d, kind: "reading" }));
  const topics = [...D.inquiries];
  const append = (page) => {
    const q = page.q ?? topics.push({ h: page.h, q: page.about, t: page.t, kind: page.kind }) - 1;
    return R.push({ w: {}, ...page, q }) - 1;
  };
  D.works.forEach(append);
  const minutes = new Map(placement?.readings.map((r) => [r.id, r.minutes]));
  R.forEach((r) => (r.m = minutes.get(r.id) ?? r.m));
  const esc = (s) => String(s).replace(/[&<>"']/g, (c) => "&#" + c.charCodeAt(0) + ";");
  const S = { have: {}, goals: [], rest: [], one: false, inks: {} };
  let saved,
    unknown = [],
    asleep = [];
  // Reference texts use the very same steps, progress marks and navigation.
  // Materialise only the entries on requested paths. The index supplies a
  // reading where one exists, otherwise the individual prerequisites.
  const entries = new Map();
  const family = topics.length;
  for (const [title, t] of D.families) topics.push({ h: esc(title), q: "", t, kind: "reference" });
  function entryStep(k) {
    if (entries.has(k)) return entries.get(k);
    const [id, title, kind, , taught, readings, , f, needs, missing] = D.entries[k];
    const n = new Set(readings);
    if (!taught) for (const i of needs) {
      // Mutual citations do not establish an order. Both texts are still
      // included by the catalogue's complete list of prerequisite entries.
      if (!D.entries[i][4] && !D.entries[i][6].includes(k)) n.add(entryStep(i));
    }
    const i = append({ id, href: "/atom/" + id, h: esc(title), p: title, kind,
      t: D.families[f][1], q: family + f, entry: k, n: [...n], missing, m: 0 });
    entries.set(k, i);
    restoreMark(R[i]);
    return i;
  }

  // Positions are only meaningful within this build. Persist the names used by /next.
  function permanent(g) {
    const id = g.slice(g.indexOf("-") + 1);
    if (g.startsWith("page-")) return "page:" + R[id].href;
    if (g.startsWith("reading-")) return "read:" + R[id].id;
    if (g.startsWith("entry-")) return "atom:" + D.entries[id][0];
    if (g.startsWith("question-")) return id;
    return g.replace("-", ":");
  }
  // Older search saves used the address of a catalogue heading as a
  // one-page goal. Resolve it on read, including secondary and resting
  // goals, and keep the usual subject id on the next explicit edit.
  const canonical = (id) => {
    if (id.startsWith("page:/atom/")) {
      const atom = id.slice("page:/atom/".length);
      return D.entries.some((e) => e[0] === atom) ? "atom:" + atom : id;
    }
    if (!id.startsWith("page:/library#")) return id;
    const course = courseFor.get(id.slice("page:/library#".length));
    return course ? "subject:" + course : id;
  };
  function local(id) {
    id = canonical(id);
    if (id.startsWith("page:")) return "page-" + R.findIndex((r) => r.href === id.slice(5));
    if (id.startsWith("read:")) return "reading-" + R.findIndex((x) => x.id === id.slice(5));
    if (id.startsWith("atom:")) return "entry-" + D.entries.findIndex((x) => x[0] === id.slice(5));
    return id.includes(":") ? id.replace(":", "-") : "question-" + id;
  }
  function restoreMark(r) {
    const x = saved.says[r.id];
    if (!x || x.at < (saved.fresh?.[D.subjects[r.t]?.id] ?? 0)) return;
    if (x.has) S.have[r.id] = "known";
    else delete S.have[r.id];
  }
  /** Can this build draw the way to a saved goal? */
  const valid = (id) => typeof id === "string" && /^[a-z0-9._:/#-]+$/i.test(id) && !!goal(local(id));
  function restore() {
    const s = saved = said();
    // Search also covers proofs, examples, families and other places which
    // aren't in any course. Their saved titles are plain, account-owned text.
    for (const [href, x] of Object.entries(s.places ?? {})) {
      if (href.startsWith("/library#") || href === "/library" || canonical("page:" + href) !== "page:" + href) continue;
      if (!/^\/[a-z][\w./-]*(?:#[\w.-]+)?$/.test(href) || href.includes("..") || R.some((r) => r.href === href)) continue;
      if (!onSite(href.split(/[/#]/)[2] ?? "")) continue;
      if (typeof x?.title !== "string" || typeof x.kind !== "string") continue;
      append({ id: href.startsWith("/atom/") ? href.slice(6) : "page:" + href, href, h: esc(x.title), p: x.title,
        kind: esc(x.kind.toLowerCase()), t: -1, about: "", n: [], m: 0 });
    }
    const goals = [s.goal, ...(s.also ?? [])].filter(valid);
    S.goals = [...new Set(goals.map(local))];
    // A goal that this build does not know may be back in the next one. It is kept beside the others, unseen, and is
    // never the first of them. "Study everything" on /next is not such a goal: a journey takes its place.
    unknown = [...new Set([s.goal, ...(s.also ?? [])].filter((id) => typeof id === "string" && id !== EVERYTHING && !valid(id)))];
    asleep = (s.rest ?? []).filter((id) => unknown.includes(id));
    const resting = new Set((s.rest ?? []).filter(valid).map(local));
    S.rest = S.goals.length > 1 ? S.goals.filter((x) => resting.has(x)) : [];
    S.one = s.turns === "one";
    S.have = {};
    if (placement) {
      const log = answers(),
        known = walked(placement, beliefOf(placement, log, s), log, wayOf(s.way));
      placement.readings.forEach((r, i) => {
        if (known(i)) S.have[r.id] = "likely";
      });
    }
    R.forEach(restoreMark);
  }
  const keep = () =>
    say((s) => {
      const [first, ...also] = S.goals.map(permanent);
      s.goal = first ?? null;
      s.journey = s.goal;
      s.also = [...also, ...unknown];
      s.rest = [...S.rest.map(permanent), ...asleep];
      s.turns = S.one ? "one" : null;
    });
  const has = (i) => !!S.have[R[i].id];
  const made = new Map();
  function goal(g) {
    if (made.has(g)) return made.get(g);
    const [kind, ...rest] = g.split("-"),
      id = rest.join("-");
    let o = null;
    if (kind === "subject") {
      const t = D.subjects.findIndex((x) => x.id === id);
      if (t >= 0) o = { h: esc(D.subjects[t].title), what: "The whole subject", aims: D.courses[t] };
    }
    if (kind === "question") {
      const q = D.inquiries.findIndex((x) => x.id === id);
      if (q >= 0) o = { h: D.inquiries[q].h, what: D.inquiries[q].q, aims: R.flatMap((r, i) => (r.q === q && r.kind !== "reading" ? [i] : [])) };
    }
    if (kind === "idea") {
      const x = D.ideas.find((x) => x.id === id);
      if (x) o = { h: x.h, what: x.q, aims: x.r };
    }
    if (kind === "reading" && /^\d+$/.test(id) && D.readings[id]) o = { h: R[id].h, what: topics[R[id].q].h, aims: [+id], own: +id };
    if (kind === "page" && /^\d+$/.test(id) && R[id]) {
      // When a synthesis is the destination, include its linked inquiries.
      // Reading it directly never starts this path.
      o = { h: R[id].h, what: R[id].about || R[id].kind, aims: [...(R[id].after ?? []), +id], own: +id };
    }
    if (kind === "entry" && /^\d+$/.test(id) && D.entries[id]) {
      const e = D.entries[id];
      const own = entryStep(+id);
      o = {
        h: esc(e[1]),
        what: `${e[2] === "statement" ? "Theorem" : e[2][0].toUpperCase() + e[2].slice(1)}, ${e[3]}`,
        aims: [...e[6].map(entryStep), own],
        own,
        entry: +id,
      };
    }
    if (!o?.aims.length) return (made.set(g, null), null);
    const want = Way.below(R, o.aims);
    // The goal has a place of its own on top.
    const body = o.own !== undefined ? new Set([...want].filter((i) => i !== o.own)) : want;
    const S = (kind === "subject" ? Way.course(R, o.aims) : Way.stages(R, body, o.aims)).map((s) => ({ ...s, h: topics[s.q].h, kind: topics[s.q].kind }));
    const part = {};
    S.forEach((s) => {
      const n = (part[s.q] = (part[s.q] ?? 0) + 1);
      if (n > 1) s.part = n;
    });
    const free = S.map((_, k) => k),
      on = o.own !== undefined ? [] : free;
    // A chapter is its own goal. A whole subject has no single end.
    if (kind === "question" && S.at(-1).q === R[o.aims[0]].q) S.at(-1).fruit = true;
    else if (kind !== "subject") S.push({ fruit: true, q: null, h: o.h, kind: R[o.own]?.kind, read: o.own !== undefined ? [o.own] : [], on });
    o = { ...o, id: g, want, stages: S, needs: Way.edges(R, S), order: S.flatMap((s) => s.read) };
    made.set(g, o);
    return o;
  }
  const planOf = (l, opt) => Plan.make(R, l.map(goal).filter(Boolean), has, opt);
  const plan = () => planOf(S.goals, { rest: S.rest, one: S.one });
  function itinerary() {
    const active = S.goals.filter((g) => !S.rest.includes(g)).map(goal);
    return active.length === 1 ? active[0].order : plan().sequence;
  }
  restore();
  return { S, R, topics, has, keep, restore, goal, planOf, plan, itinerary, local, permanent, canonical, valid };
}
