import { Way } from "./way.js";
import { Plan } from "./plan.js";
import { wayOf } from "../../lib/study/way";
import { said, say, answers, beliefOf, walked } from "../../lib/study/next";

// The map, home and What next use one order and one account record.
export function makeJourney(D, placement) {
  const R = D.readings;
  const minutes = new Map(placement?.readings.map((r) => [r.id, r.minutes]));
  R.forEach((r) => (r.m = minutes.get(r.id) ?? r.m));
  const esc = (s) => String(s).replace(/[&<>"']/g, (c) => "&#" + c.charCodeAt(0) + ";");
  const S = { have: {}, met: new Set(), goals: [], rest: [], one: false, inks: {} };

  // Positions are only meaningful within this build. Persist the names used by /next.
  function permanent(g) {
    const id = g.slice(g.indexOf("-") + 1);
    if (g.startsWith("reading-")) return "read:" + R[id].id;
    if (g.startsWith("entry-")) return "atom:" + D.entries[id][0];
    if (g.startsWith("question-")) return id;
    return g.replace("-", ":");
  }
  function local(id) {
    if (id.startsWith("read:")) return "reading-" + R.findIndex((x) => x.id === id.slice(5));
    if (id.startsWith("atom:")) return "entry-" + D.entries.findIndex((x) => x[0] === id.slice(5));
    return id.includes(":") ? id.replace(":", "-") : "question-" + id;
  }
  function restore() {
    const s = said();
    const valid = (id) => typeof id === "string" && /^[a-z0-9._:/-]+$/i.test(id) && goal(local(id));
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
      if (!x || x.at < (s.fresh?.[D.subjects[r.t].id] ?? 0)) continue;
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
  /** Of a chapter its main line; the readings beside it can wait. */
  const main_ = (l) => l.filter((i) => R[i].s || !l.some((j) => R[j].q === R[i].q && R[j].s));
  function goal(g) {
    if (made.has(g)) return made.get(g);
    const [kind, ...rest] = g.split("-"),
      id = rest.join("-");
    let o = null;
    if (kind === "subject") {
      const t = D.subjects.findIndex((x) => x.id === id);
      if (t >= 0) o = { h: esc(D.subjects[t].title), what: "The whole subject", aims: main_(R.flatMap((r, i) => (r.t === t ? [i] : []))) };
    }
    if (kind === "question") {
      const q = D.inquiries.findIndex((x) => x.id === id);
      if (q >= 0) o = { h: D.inquiries[q].h, what: D.inquiries[q].q, aims: main_(R.flatMap((r, i) => (r.q === q ? [i] : []))) };
    }
    if (kind === "idea") {
      const x = D.ideas.find((x) => x.id === id);
      if (x) o = { h: x.h, what: x.q, aims: x.r };
    }
    if (kind === "reading" && /^\d+$/.test(id) && R[id]) o = { h: R[id].h, what: D.inquiries[R[id].q].h, aims: [+id], own: +id };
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
    const S = (kind === "subject" ? Way.course(R, o.aims) : Way.stages(R, body, o.aims)).map((s) => ({ ...s, h: D.inquiries[s.q].h }));
    const part = {};
    S.forEach((s) => {
      const n = (part[s.q] = (part[s.q] ?? 0) + 1);
      if (n > 1) s.part = n;
    });
    const free = S.map((_, k) => k),
      on = o.own !== undefined ? [] : free;
    // A chapter is its own goal. A whole subject has no single end.
    if (kind === "question" && S.at(-1).q === R[o.aims[0]].q) S.at(-1).fruit = true;
    else if (kind !== "subject") S.push({ fruit: true, q: null, h: o.h, read: o.own !== undefined ? [o.own] : [], on });
    o = { ...o, id: g, want, stages: S, needs: Way.edges(R, S), order: S.flatMap((s) => s.read) };
    made.set(g, o);
    return o;
  }
  const planOf = (l, opt) => Plan.make(R, l.map(goal).filter(Boolean), has, opt);
  const plan = () => planOf(S.goals, { rest: S.rest, one: S.one });
  const finalSteps = (o) => (o.entry === undefined || D.entries[o.entry][4] ? [] : [...o.gap, o.entry]);
  const pending = (o) => finalSteps(o).filter((k) => !S.met.has(k));
  // A single path keeps its chapter order, even when revisiting a completed text.
  // For several paths Plan orders only the work ahead. Keep the work behind in the
  // order the reader completed it, so Back still works after the plan takes a turn.
  function itinerary() {
    const active = S.goals.filter((g) => !S.rest.includes(g)).map(goal);
    const all = [...new Set(active.flatMap((o) => o.order))];
    const { says } = said();
    const readings = S.goals.length === 1 ? all : [
      ...all.filter(has).sort((a, b) => (says[R[a].id]?.at ?? 0) - (says[R[b].id]?.at ?? 0)),
      ...plan().order,
    ];
    return { readings, entries: [...new Set(active.flatMap(finalSteps))] };
  }
  restore();
  return { S, has, keep, restore, goal, planOf, plan, finalSteps, pending, itinerary };
}
