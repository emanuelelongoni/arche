import { Way } from "./way.js";
import { Plan } from "./plan.js";
import { wayOf } from "../../lib/study/way";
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
  const S = { have: {}, met: new Set(), goals: [], rest: [], one: false, inks: {} };

  // Positions are only meaningful within this build. Persist the names used by /next.
  function permanent(g) {
    const id = g.slice(g.indexOf("-") + 1);
    if (g.startsWith("page-")) return "page:" + R[id].href;
    if (g.startsWith("reading-")) return "read:" + R[id].id;
    if (g.startsWith("entry-")) return "atom:" + D.entries[id][0];
    if (g.startsWith("question-")) return id;
    return g.replace("-", ":");
  }
  function local(id) {
    if (id.startsWith("page:")) return "page-" + R.findIndex((r) => r.href === id.slice(5));
    if (id.startsWith("read:")) return "reading-" + R.findIndex((x) => x.id === id.slice(5));
    if (id.startsWith("atom:")) return "entry-" + D.entries.findIndex((x) => x[0] === id.slice(5));
    return id.includes(":") ? id.replace(":", "-") : "question-" + id;
  }
  function restore() {
    const s = said();
    // Search also covers proofs, examples, families and other places which
    // aren't in any course. Their saved titles are plain, account-owned text.
    for (const [href, x] of Object.entries(s.places ?? {})) {
      if (!/^\/[a-z][\w./-]*(?:#[\w.-]+)?$/.test(href) || href.includes("..") || R.some((r) => r.href === href)) continue;
      if (typeof x?.title !== "string" || typeof x.kind !== "string") continue;
      append({ id: href.startsWith("/atom/") ? href.slice(6) : "page:" + href, href, h: esc(x.title), p: x.title,
        kind: esc(x.kind.toLowerCase()), t: -1, about: "", n: [], m: 0 });
    }
    const valid = (id) => typeof id === "string" && /^[a-z0-9._:/#-]+$/i.test(id) && goal(local(id));
    const goals = [s.goal, ...(s.also ?? [])].filter(valid);
    S.goals = [...new Set(goals.map(local))];
    S.rest =
      S.goals.length > 1
        ? (s.rest ?? [])
            .filter(valid)
            .map(local)
            .filter((x) => S.goals.includes(x))
        : [];
    S.one = s.turns === "one";
    S.met = new Set(D.entries.flatMap(([id], i) => (s.says[id]?.has ? [i] : [])));
    S.have = {};
    if (placement) {
      const log = answers(),
        known = walked(placement, beliefOf(placement, log, s), log, wayOf(s.way));
      placement.readings.forEach((r, i) => {
        if (known(i)) S.have[r.id] = "likely";
      });
    }
    for (const r of R) {
      const x = s.says[r.id];
      if (!x || x.at < (s.fresh?.[D.subjects[r.t]?.id] ?? 0)) continue;
      if (x.has) S.have[r.id] = "known";
      else delete S.have[r.id];
    }
  }
  const keep = () =>
    say((s) => {
      const [first, ...also] = S.goals.map(permanent);
      s.goal = first ?? null;
      s.journey = s.goal;
      s.also = also;
      s.rest = S.rest.map(permanent);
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
    if (kind === "page" && /^\d+$/.test(id) && R[id]) o = { h: R[id].h, what: R[id].about || R[id].kind, aims: [+id], own: +id };
    if (kind === "entry" && /^\d+$/.test(id) && D.entries[id]) {
      const e = D.entries[id];
      o = {
        h: esc(e[1]),
        what: `${e[2] === "statement" ? "Theorem" : e[2][0].toUpperCase() + e[2].slice(1)}, ${e[3]}`,
        aims: e[5],
        entry: +id,
        gap: e[6],
      };
    }
    if (!o || (!o.aims.length && o.entry === undefined)) return (made.set(g, null), null);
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
  const finalSteps = (o) => (o.entry === undefined || D.entries[o.entry][4] ? [] : [...o.gap, o.entry]);
  const pending = (o) => finalSteps(o).filter((k) => !S.met.has(k));
  function itinerary() {
    const active = S.goals.filter((g) => !S.rest.includes(g)).map(goal);
    const readings = active.length === 1 ? active[0].order : plan().sequence;
    const pages = new Set(readings.map((i) => R[i].href));
    const entries = [...new Set(active.flatMap(finalSteps))].filter((i) => !pages.has("/atom/" + D.entries[i][0]));
    return { readings, entries };
  }
  restore();
  return { S, R, topics, has, keep, restore, goal, planOf, plan, finalSteps, pending, itinerary, local, permanent };
}
