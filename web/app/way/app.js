import { Way } from "./way.js";
import { Plan } from "./plan.js";
import { Ref } from "./ref.js";
import { Grove, plant } from "./grove.js";
import { data } from "../../components/study/readings";
import { wayOf } from "../../lib/study/way";
import { said, say, answers, beliefOf, walked } from "../../lib/study/next";
import { onDone } from "../../lib/study/drilled";

export function mountWay(root) {
  const life = new AbortController(),
    { signal } = life;
  const listen = (type, f) =>
    window.addEventListener(
      type,
      (e) => {
        if (R) f(e);
      },
      { signal },
    );
  const $ = (s, e = root) => e.querySelector(s),
    $$ = (s, e = root) => [...e.querySelectorAll(s)];
  const esc = (s) => String(s).replace(/[&<>"']/g, (c) => "&#" + c.charCodeAt(0) + ";");
  const main = $("#main");
  let D,
    R,
    placement,
    from = null;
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
      s.also = also;
      s.rest = S.rest.map(permanent);
      s.turns = S.one ? "one" : null;
    });
  const has = (i) => !!S.have[R[i].id];
  function mark(indices, value) {
    const at = Date.now();
    say((s) => {
      for (const i of indices) {
        const id = R[i].id;
        if (has(i) === !!value) continue;
        s.says[id] = { has: !!value, at };
        if (value) S.have[id] = value;
        else delete S.have[id];
      }
    });
  }
  const give = mark;
  function take(l) {
    const gone = new Set(l);
    R.forEach((r, i) => {
      if (has(i) && [...Way.below(R, [i])].some((j) => gone.has(j))) gone.add(i);
    });
    mark(gone, false);
  }
  // ── Goals: subject-x, question-x, idea-x, reading-12, entry-345 ────────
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
  const left = (o) => o.order.filter((i) => !has(i));
  const next = (o) => left(o)[0];
  /** Everything that could be read now, one from each stage. */
  const open = (o) =>
    o.stages.flatMap((s) => {
      const i = s.read.find((i) => !has(i));
      return i !== undefined && R[i].n.every((j) => has(j) || !o.want.has(j)) ? [i] : [];
    });
  const hours = (l) => {
    const m = l.reduce((a, i) => a + R[i].m, 0);
    return m < 60 ? `${m} minutes` : m < 90 ? "about an hour" : `about ${Math.round(m / 60)} hours`;
  };
  const n = (k, w) => `${k} ${w}${k === 1 ? "" : "s"}`;
  const cur = () => S.goals[0] && goal(S.goals[0]);
  // ── Several goals in one plan ──────────────────────────────────────────
  const INKS = [
    [201, 118, 28],
    [44, 104, 156],
    [140, 66, 128],
    [186, 66, 48],
    [40, 130, 128],
    [96, 92, 176],
  ];
  const css = (c) => `rgb(${c.join(" ")})`;
  const ink = (g) => {
    if (S.inks[g] === undefined) {
      const used = S.goals.map((x) => S.inks[x]);
      S.inks[g] = [...INKS.keys()].find((k) => !used.includes(k)) ?? S.goals.length % INKS.length;
    }
    return INKS[S.inks[g]];
  };
  const planOf = (l, opt) => Plan.make(R, l.map(goal).filter(Boolean), has, opt);
  const plan = () => planOf(S.goals, { rest: S.rest, one: S.one });
  const short = (g) => goal(g).h;
  const list = (l) => (l.length < 2 ? l.join("") : `${l.slice(0, -1).join(", ")} and ${l.at(-1)}`);
  const dot = (g) => `<i class="dot" style="background:${css(ink(g))}"></i>`;
  /** What the goals have to do with one another, in a sentence or two. */
  const relate = (p) => {
    const out = p.lanes
        .filter((l) => l.state === "within")
        .map((l) => `${l.h} lies wholly on the way to ${short(l.host)}, so it costs nothing extra.`),
      k = p.shared.filter((i) => p.run.filter((l) => l.want.has(i)).length > 1).length;
    if (p.run.length === 2)
      out.push(
        k
          ? `${n(k, "reading")} ${k === 1 ? "serves" : "serve"} both, and you read ${k === 1 ? "it" : "them"} once.`
          : "They have no reading in common.",
      );
    if (p.run.length > 2)
      out.push(
        k
          ? `${n(k, "reading")} ${k === 1 ? "serves" : "serve"} more than one of them, and you read ${k === 1 ? "it" : "each"} once.`
          : "No two of them have a reading in common.",
      );
    if (p.run.length > 3 && !S.one)
      out.push(
        `With ${p.run.length} at once each has to wait for the others, up to ${wait(p)} readings. If you let some rest, the others come sooner.`,
      );
    return out.join(" ");
  };
  const wait = (p) =>
    Math.max(
      0,
      ...p.run.map((l) => {
        let w = 0,
          m = 0;
        p.order.slice(0, l.after).forEach((i) => {
          w = l.want.has(i) ? 0 : w + 1;
          m = Math.max(m, w);
        });
        return m;
      }),
    );
  let picked = [];
  const LEAF = (c = "") =>
    `<svg class="leaf ${c}" viewBox="-5 -8 10 16" aria-hidden="true"><path d="M0-7.4A8.5 8.5 0 0 1 0 7.4A8.5 8.5 0 0 1 0-7.4Z"/></svg>`;
  const leaves = (l, nx) =>
    `<span class="leaves" role="img" aria-label="${l.filter(has).length} of ${l.length} readings done">${l.map((i) => LEAF(has(i) ? "has" : i === nx ? "now" : "")).join("")}</span>`;
  const state = (s, nx) =>
    s.fruit && !s.read.length ? "" : s.read.every(has) ? "has" : s.read.includes(nx) ? "now" : s.read.some(has) ? "part" : "";

  // ── The picture ────────────────────────────────────────────────────────
  function tree(o, { small, chosen, room } = {}) {
    const wide = Math.max(...levels(o)),
      W = small ? 12 : Math.max(118, Math.min(172, room ? room / Math.max(wide, 3) - 18 : 160)),
      H = small ? 12 : 66;
    const L = Way.layout(o.needs, small ? { w: 16, h: 16, gap: 20, row: 38 } : { w: W, h: H, gap: 16, row: 116 });
    const nx = next(o),
      done = o.stages.map((s) => state(s, nx) === "has");
    const held = o.stages.map((_, k) => {
      let c = 0;
      const seen = new Set();
      const go = (j) => o.needs.forEach((l, i) => l.includes(j) && !seen.has(i) && (seen.add(i), c++, go(i)));
      go(k);
      return c;
    });
    const line = L.lines
      .map(
        (e) =>
          `<path data-e="${e.from}-${e.to}" class="${done[e.from] ? "has" : ""}" style="stroke-width:${(small ? 1.4 : 1.6) + Math.sqrt(held[e.from]) * (small ? 0.35 : 0.6)}" d="${Way.curve(e.pts, small ? 0 : H)}"/>`,
      )
      .join("");
    if (small) {
      const p = 14;
      return `<svg class="mini" viewBox="${-p} ${-p} ${L.width + 2 * p} ${L.height + 2 * p}" role="img" aria-label="${o.stages.length - 1} stages lead to the goal"><g class="lines">${line}</g>${o.stages.map((s, k) => (s.fruit ? `<circle class="fruit" cx="${L.at[k][0]}" cy="${L.at[k][1]}" r="8"/>` : `<path class="leaf ${state(s, nx)}" transform="translate(${L.at[k]}) scale(1.15)" d="M0-7.4A8.5 8.5 0 0 1 0 7.4A8.5 8.5 0 0 1 0-7.4Z"/>`)).join("")}</svg>`;
    }
    const fit = room && room > 300 ? Math.max(0.66, Math.min(1, room / (L.width + 8))) : 1;
    return `<div class="tree" style="zoom:${fit.toFixed(3)};width:${L.width}px;height:${L.height}px"><svg class="lines" width="${L.width}" height="${L.height}" aria-hidden="true">${line}</svg>${o.stages.map((s, k) => `<button type="button" class="stage ${state(s, nx)} ${s.fruit ? "goal" : ""}" data-k="${k}" aria-pressed="${k === chosen}" style="${s.fruit && s.for ? `background:${css(ink(s.for[0]))};border-color:${css(ink(s.for[0]))};color:#fff;` : ""}left:${L.at[k][0] - W / 2}px;top:${L.at[k][1] - H / 2}px;width:${W}px;min-height:${H}px"><b>${name(s)}</b>${s.fruit ? "" : s.for ? `<span class="dots2">${s.for.map(dot).join("")}</span>` : s.read.length ? leaves(s.read, nx) : ""}</button>`).join("")}</div>`;
  }
  const levels = (o) => {
    const lv = [],
      c = {};
    o.needs.forEach((l, k) => {
      lv[k] = l.length ? 1 + Math.max(...l.map((j) => lv[j])) : 0;
      c[lv[k]] = (c[lv[k]] ?? 0) + 1;
    });
    return Object.values(c);
  };
  const name = (s) => s.h + (s.part ? `, part ${s.part}` : "");

  // ── Frame ──────────────────────────────────────────────────────────────
  const MARK = `<svg viewBox="-3 -4.4 7 7" width="27" height="27" aria-hidden="true"><path d="M-0.5 2.2L-0.5 1A0.5 0.5 0 0 0 -1 0.5A1.5 1.5 0 0 1 -2.5 -1A3 3 0 0 1 3.5 -1A2.5 2.5 0 0 1 1 1.5A0.5 0.5 0 0 1 0.5 1A0.5 0.5 0 0 1 1 0.5A1.5 1.5 0 0 0 2.5 -1A2 2 0 0 0 -1.5 -1A0.5 0.5 0 0 0 -1 -0.5A0.5 0.5 0 0 0 -0.5 -1A1 1 0 0 1 1.5 -1A0.5 0.5 0 0 1 1 -0.5A0.5 0.5 0 0 1 0.5 -1" fill="none" stroke="var(--sign)" stroke-width=".56" stroke-linecap="round" stroke-linejoin="round"/><circle cx=".5" cy="-1" r=".42" fill="var(--fruit)"/></svg>`;
  const GLASS = `<svg viewBox="0 0 24 24" width="18" height="18" aria-hidden="true"><path d="M16.5 10.5a6 6 0 1 1-12 0a6 6 0 0 1 12 0M15 15l5 5" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round"/></svg>`;
  const PLACES = [
    ["subjects", "Subjects"],
    ["journey", "Your journey"],
    ["reference", "Reference"],
    ["more", "Look around"],
  ];
  function frame(at) {
    $("#top").innerHTML =
      `<a class="mark" href="#start" aria-label="Archē, to the start">${MARK}<i>Archē</i></a><nav aria-label="Main">${PLACES.map(([h, t]) => `<a href="#${h}"${h === at ? ' aria-current="page"' : ""}>${t}</a>`).join("")}</nav><a class="find" href="#find"${at === "find" ? ' aria-current="page"' : ""}>${GLASS}<span>Find anything</span></a>`;
    $("#tabs").innerHTML = [
      ["start", "Start"],
      ["subjects", "Subjects"],
      ["journey", "Journey"],
      ["reference", "Reference"],
      ["more", "More"],
    ]
      .map(([h, t]) => `<a href="#${h}"${h === at ? ' aria-current="page"' : ""}>${t}</a>`)
      .join("");
  }

  // ── Search ─────────────────────────────────────────────────────────────
  let index;
  const flat = (s) =>
    s
      .normalize("NFD")
      .replace(/[\u0300-\u036f]/g, "")
      .replace(/[‘’]/g, "'")
      .toLowerCase();
  const text = (h) => {
    const e = document.createElement("div");
    e.innerHTML = h;
    return e.textContent;
  };
  function find(q, t = null) {
    index ??= [
      ...D.subjects.flatMap((x, k) =>
        x.n
          ? [{ g: `subject-${x.id}`, p: flat(x.title), h: esc(x.title), kind: "Subject", w: 9, href: `#subject-${x.id}`, t: x.title }]
          : [],
      ),
      ...D.ideas.map((x) => ({
        g: "idea-" + x.id,
        p: flat(text(x.h + " " + x.q)),
        h: x.h,
        kind: "Idea",
        w: 5,
        href: "#to-idea-" + x.id,
        t: "Across subjects",
      })),
      ...D.inquiries.map((x) => ({
        g: `question-${x.id}`,
        p: flat(text(x.h) + " " + x.p),
        h: x.h,
        sub: x.q,
        kind: "Chapter",
        w: 5,
        href: `#question-${x.id}`,
        t: D.subjects[x.t].title,
      })),
      ...R.map((r, i) => ({
        g: `reading-${i}`,
        p: flat(r.p),
        h: r.h,
        kind: "Reading",
        w: 4,
        href: `#read-${i}`,
        t: D.subjects[r.t].title,
      })),
      ...D.entries.map((e, i) => ({
        g: `entry-${i}`,
        p: flat(e[1]),
        h: esc(e[1]),
        kind: { statement: "Theorem", definition: "Definition", technique: "Technique" }[e[2]] ?? "Object",
        w: e[4] ? 3 : e[1].endsWith("…") ? 0 : 1.5,
        href: `#entry-${i}`,
        t: e[3],
        none: false,
      })),
    ];
    const words = flat(q)
      .split(/[^\p{L}\p{N}']+/u)
      .filter((w) => w && !["the", "of", "a", "an", "is", "what", "in"].includes(w));
    if (!words.length) return [];
    const out = [];
    for (const x of index) {
      if (t && x.t !== t) continue;
      let sc = 0;
      for (const w of words) {
        const k = x.p.search(new RegExp(`(^|[^\\p{L}\\p{N}])${w}`, "u"));
        if (k < 0) {
          sc = -1;
          break;
        }
        sc += 4 + (new RegExp(`(^|[^\\p{L}])${w}(s|'s)?($|[^\\p{L}])`, "u").test(x.p) ? 3 : 0) + (k === 0 ? 1.5 : 0);
      }
      if (sc > 0) out.push([sc / words.length + x.w * 0.7 - x.p.length / 45, x]);
    }
    return out.sort((a, b) => b[0] - a[0]).map((x) => x[1]);
  }
  const hit = (x) =>
    `<li><small>${x.kind}, ${esc(x.t)}</small><a class="hit" href="${x.ext ?? x.href}"${x.ext ? ' target="_blank" rel="noopener"' : ""}>${x.h}</a>${x.sub ? `<p>${x.sub}</p>` : ""}${x.none ? '<span class="quiet">needs nothing before it</span>' : `<a class="get" href="#to-${x.g}">Get here</a>`}</li>`;
  const results = (q, t) => {
    const l = q.trim().length > 1 ? find(q, t) : [];
    return l.length
      ? `<ol class="hits">${l.slice(0, 24).map(hit).join("")}</ol>${l.length > 24 ? `<p class="quiet">${l.length - 24} more. One more word helps.</p>` : ""}`
      : q.trim().length > 1
        ? "<p>Nothing has these words in its name. Try fewer, or another name for it.</p>"
        : "";
  };

  // ── Pages ──────────────────────────────────────────────────────────────
  const subjects = () =>
    [...D.subjects]
      .sort((a, b) => Ref.sort(a.title, b.title))
      .map((x) => ({ ...x, g: `subject-${x.id}` }))
      .filter((x) => x.n);
  const tiles = () =>
    `<ul class="tiles">${subjects()
      .map((x) => {
        const o = goal(x.g),
          own = o.aims,
          d = own.filter(has).length,
          on = S.goals.includes(x.g),
          p = picked.includes(x.g);
        return `<li${p ? ' class="picked"' : ""}><a href="#${x.g}"><b>${on ? dot(x.g) : ""}${esc(x.title)}</b><span>${d ? `${d} of ${own.length} readings done` : n(own.length, "reading")}</span></a>${on ? "" : `<button type="button" class="plus" data-pick="${x.g}" aria-pressed="${p}" aria-label="Choose ${esc(x.title)} together with others">${p ? "✓" : "+"}</button>`}<button type="button" class="btn" data-go="${x.g}">${on ? "Go on" : S.goals.length ? "Add" : "Start"}<span class="sr"> ${esc(x.title)} from the beginning</span></button></li>`;
      })
      .join("")}</ul>`;
  /** What was gathered, before it begins. */
  function tray() {
    $("#tray")?.remove();
    picked = picked.filter((g) => !S.goals.includes(g));
    if (!picked.length) return;
    const p = planOf([...S.goals, ...picked], { rest: S.rest }),
      box = document.createElement("div");
    box.id = "tray";
    box.setAttribute("role", "status");
    box.innerHTML = `<p><b>${list(picked.map(short))}</b>${S.goals.length ? " beside what you have" : ""}: ${n(p.order.length, "reading")}, ${hours(p.order)}. ${picked.length + S.goals.length < 2 ? "Choose another to study beside it." : relate(p)}</p><span><button type="button" class="link" data-unpick>Clear</button> <button type="button" class="btn btn--go" data-together>${picked.length > 1 ? "Start together" : S.goals.length ? "Add it" : "Start"}</button></span>`;
    root.append(box);
  }

  let mount = null,
    wood = null,
    held = null;
  /** The picture beside the question: the whole library, until something is chosen; then the way to that. */
  function picture() {
    const box = $("#demo");
    held = null;
    if (mount) return;
    box.innerHTML = `<div class="wood"><canvas tabindex="0" role="application" aria-label="The whole library as a country of mountains. What stands higher rests on more. A tree is a chapter, a bough a reading, a leaf a definition or a theorem. Up and down choose a name, Enter goes there, minus goes back."></canvas><div class="wood-top"><span class="where" aria-live="polite"></span><button type="button" class="icon" data-wood="large" aria-pressed="false">Larger</button></div></div>`;
    const where = $(".where", box);
    let last;
    const said = (p) => {
      if (String(p) === last) return;
      last = String(p);
      if (!p.length)
        return void (where.innerHTML =
          innerWidth < 860
            ? "Higher ground rests on more. Tap a name."
            : `${D.entries.length.toLocaleString("en-GB")} entries, a leaf for each. The higher a chapter stands, the more it rests on.`);
      const t = wood.trees[p[0]],
        b = p.length > 1 && t.boughs[p[1]],
        w = p.length > 2 && b.twigs[p[2]],
        T = D.subjects[t.s];
      const g = w
        ? w.reading !== undefined && `reading-${w.reading}`
        : b
          ? b.q !== undefined && `question-${D.inquiries[b.q].id}`
          : T && `subject-${T.id}`;
      const crumbs = [["The whole library", ""], [t.text, p[0]], ...(b ? [[b.text, p.slice(0, 2)]] : []), ...(w ? [[w.text, p]] : [])];
      where.innerHTML = `<span class="crumb">${crumbs.map(([x, q], i) => (i === crumbs.length - 1 ? `<b>${esc(x)}</b>` : `<button type="button" class="link" data-wood="to" data-path="${q}">${esc(x)}</button><span class="sl"> / </span>`)).join("")}</span>${g && goal(g) ? ` <button type="button" class="icon" data-show="${g}">Get here</button>` : b?.fern ? ' <span class="quiet">not told in a reading yet</span>' : ""}`;
    };
    mount = new Grove($("canvas", box), D, (wood ??= plant(D)), {
      pick: (g) => choose(g),
      moved: said,
      keep: () => {
        const b = $("canvas", box).getBoundingClientRect();
        return $$(".where,.wood .icon", box)
          .map((e) => e.getBoundingClientRect())
          .map((e) => [e.left - b.left, e.top - b.top, e.right - b.left, e.bottom - b.top]);
      },
    });
    light();
  }
  /** The ways one has begun, on the grove. A leaf that serves two goals has the colours of both. */
  const light = () => {
    if (!mount) return;
    const p = plan(),
      l = p.lanes.filter((x) => x.state !== "rest"),
      i = p.order[0];
    mount.show({
      goals: l.map((x) => ({ want: x.want, ink: ink(x.id) })),
      had: has,
      next: i === undefined ? [] : [{ i, ink: [28, 52, 38] }],
    });
  };
  const close = () => {
    mount?.destroy();
    mount = null;
    root.classList.remove("wide");
  };
  /** What a goal would mean beside those one has. */
  function joins(g) {
    if (!S.goals.length || S.goals.includes(g)) return "";
    const p = plan(),
      a = Plan.adds(p, goal(g), has);
    if (!a.left.length || !p.run.length) return "";
    if (a.host) return `It lies wholly on your way to ${a.host.h}. Beside it, it adds nothing.`;
    const k = a.left.length - a.fresh.length,
      more = `Beside what you have it adds ${n(a.fresh.length, "reading")}, ${hours(a.fresh)}`;
    return `${k ? `${k} of them ${k === 1 ? "is" : "are"} on your way already. ` : ""}${more}.${a.holds.length ? ` ${list(a.holds.map((l) => l.h))} ${a.holds.length === 1 ? "lies" : "lie"} on the way to it.` : ""}`;
  }
  const begin = (g, l) =>
    !l.length && !g.startsWith("entry-")
      ? ""
      : S.goals.includes(g)
        ? `<button type="button" class="btn btn--go" data-go="${g}">Go on</button>`
        : !S.goals.length
          ? `<button type="button" class="btn btn--go" data-go="${g}">Start this journey</button>`
          : `<button type="button" class="btn btn--go" data-go="${g}">Study it beside the rest</button> <button type="button" class="btn" data-only="${g}">Only this for now</button>`;
  function choose(g) {
    const x = goal(g),
      box = $("#demo");
    if (!x || held === g) return;
    close();
    held = g;
    $$("#tries [data-show]").forEach((b) => b.setAttribute("aria-pressed", b.dataset.show === g));
    const l = left(x),
      e = x.entry !== undefined && D.entries[x.entry],
      j = joins(g);
    const open =
      x.own !== undefined
        ? `<a class="link" href="#read-${x.own}">Open this reading</a>`
        : e
          ? `<a class="link" href="/atom/${e[0]}" target="_blank" rel="noopener">Open this entry</a>`
          : "";
    box.innerHTML = `<div class="way"><button type="button" class="link" data-wood="back">Back to the whole library</button><figcaption><small>${x.what}</small><b>${x.h}</b><span>${x.order.length ? `${n(l.length, "reading")} ${x.order.length === l.length ? "from the very beginning" : "left"}, ${hours(l)}` : "No reading leads here yet"}</span>${warning(x)}${j ? `<p>${j}</p>` : ""}</figcaption><a class="mini-a" href="#to-${g}" aria-label="See the journey">${tree(x, { small: true })}</a><p>${begin(g, l)}</p><p><a class="link" href="#to-${g}">See the stages</a> ${open} ${l.length && !S.goals.includes(g) && !picked.includes(g) ? `<button type="button" class="link" data-pick="${g}" data-wood="back">Choose others beside it</button>` : ""}</p></div>`;
    if (innerWidth < 860) box.scrollIntoView({ block: "nearest" });
  }
  function start() {
    const p = plan(),
      o = S.goals.length > 1 ? null : cur(),
      any = S.goals.length > 0,
      pick = D.tries;
    const ask = `<label class="ask">${GLASS}<span class="sr">What do you want to understand?</span><input id="q" type="search" placeholder="Sylow, compact, Fourier…" autocomplete="off"></label><div id="hits" aria-live="polite"></div>`;
    main.innerHTML = `<section class="hero hero--wood"><div>${any ? `<h1>Go on</h1>${o ? card(o) : turn(p)}<p><a href="#journey">${o ? `Your journey to ${o.h}` : `Your ${p.lanes.length} journeys`}</a></p><h2 class="else">Something else?</h2>${ask}` : `<h1>What do you want to understand?</h1><p class="lead">Name a theorem, an idea or a whole subject, or pick a leaf. Archē shows what it rests on and takes you there one reading at a time.</p>${ask}<p class="tries" id="tries"><span>For example</span> ${pick.map(([g, t]) => `<button type="button" data-show="${g}" aria-pressed="false">${t}</button>`).join("")}</p>`}</div><figure id="demo"></figure></section><section><h2>${any ? "Subjects" : "Or start a subject from the beginning"}</h2><p class="quiet">Several at once? Choose them with the plus. What they share you read once.</p>${tiles()}</section>`;
    picture();
    $(".hero").onclick = (e) => {
      const b = e.target.closest("[data-show],[data-wood]");
      if (!b) {
        const a = e.target.closest('#hits a[href^="#to-"]');
        if (a && innerWidth >= 860) {
          e.preventDefault();
          choose(a.hash.slice(4));
        }
        return;
      }
      if (b.dataset.show) {
        if (b.getAttribute("aria-pressed") === "true") {
          b.setAttribute("aria-pressed", "false");
          picture();
        } else choose(b.dataset.show);
        return;
      }
      const w = b.dataset.wood;
      if (w === "back") {
        $$("#tries [data-show]").forEach((x) => x.setAttribute("aria-pressed", "false"));
        picture();
        found();
        $("canvas").focus({ preventScroll: true });
      }
      if (w === "to") mount.go(b.dataset.path ? b.dataset.path.split(",").map(Number) : []);
      if (w === "large") {
        const on = root.classList.toggle("wide");
        b.textContent = on ? "Smaller" : "Larger";
        b.setAttribute("aria-pressed", on);
      }
    };
    typing();
  }
  /** What the words in the field mean lights up on the mountain. */
  function found() {
    const v = $("#q")?.value.trim() ?? "";
    if (!mount) return;
    if (v.length < 2) return light();
    mount.show({
      had: has,
      found: find(v)
        .slice(0, 24)
        .flatMap((x) => {
          const g = x.g ?? "",
            id = g.slice(g.indexOf("-") + 1);
          return g.startsWith("entry-") ? [`e${id}`] : g.startsWith("reading-") ? [`r${id}`] : (goal(g)?.aims ?? []).map((i) => `r${i}`);
        }),
    });
  }
  listen("keydown", (e) => {
    if (e.key === "Escape" && root.classList.contains("wide")) $('[data-wood="large"]').click();
  });
  const typing = (t) => {
    const q = $("#q");
    if (q)
      q.oninput = () => {
        $("#hits").innerHTML = results(q.value, t);
        $("#tries")?.toggleAttribute("hidden", q.value.trim().length > 1);
        if (held && !t && $("#demo")) picture();
        found();
      };
  };

  /** The next reading of a journey, why it comes now, and what else is open. */
  function card(o) {
    const i = next(o);
    if (i === undefined)
      return `<div class="next"><h2>${pending(o).length ? (o.order.length ? "You have finished the readings" : "Read the entry") : "You are there"}</h2>${last(o)}<p><a href="#subjects">Choose what comes now</a></p></div>`;
    const why = R.flatMap((r, k) =>
      o.want.has(k) && !has(k) && r.n.includes(i) && r.w[i] ? [`You need it for “${r.h}” ${r.w[i]}`] : [],
    )[0];
    const other = open(o)
      .filter((k) => k !== i)
      .slice(0, 3);
    return `<div class="next"><small>${left(o).length === o.order.length ? "First" : "Next"}, ${hours([i])}, ${esc(D.subjects[R[i].t].title)}</small><h2><a href="#read-${i}">${R[i].h}</a></h2>${why ? `<p>${why}</p>` : ""}<p><a class="btn btn--go" href="#read-${i}">Read it</a> <button type="button" class="link" data-know="${i}">I know this</button></p>${other.length ? `<p class="or">Just as well now:</p><ul>${other.map((k) => `<li><a href="#read-${k}">${R[k].h}</a></li>`).join("")}</ul>` : ""}</div>`;
  }
  const warning = (o) =>
    (o.entry !== undefined && [...o.gap, o.entry].some((i) => D.entries[i][9])) || o.order.some((i) => R[i].missing)
      ? "<p>Some prerequisites are missing from the library. There may be gaps along this path.</p>"
      : "";
  // Readings are only part of the way when the destination is an entry that no reading covers.
  const finalSteps = (o) => (o.entry === undefined || D.entries[o.entry][4] ? [] : [...o.gap, o.entry]);
  const pending = (o) => finalSteps(o).filter((k) => !S.met.has(k));
  function last(o) {
    if (o.entry === undefined) return "";
    const steps = finalSteps(o);
    if (!steps.length) return `<p><a href="#entry-${o.entry}">Open the entry</a></p>`;
    const todo = pending(o);
    return `<p>${todo.length ? "After the readings, continue in the library." : "You have read the entries too."}</p>
      <details ${!left(o).length ? "open" : ""}><summary>${steps.length === 1 ? "One entry" : steps.length + " entries in order"}</summary>
      <ol>${steps
        .map(
          (k) => `<li><a href="/atom/${D.entries[k][0]}" target="_blank" rel="noopener">${esc(D.entries[k][1])}</a>
        <button type="button" class="link" data-met="${k}">${S.met.has(k) ? "Mark unread" : "I’ve read this"}</button></li>`,
        )
        .join("")}</ol></details>`;
  }

  function stage(o, k) {
    const s = o.stages[k],
      nx = next(o);
    if (s.fruit && !s.read.length) return `<div class="about"><h2>${o.h}</h2><p>${o.what}</p>${last(o)}</div>`;
    const all = s.read.every(has);
    const lower = Way.below(R, s.read);
    return `<div class="about"><small>${esc(D.subjects[R[s.read[0]].t].title)}</small><h2>${name(s)}</h2>${s.q !== null ? `<p>${D.inquiries[s.q].q}</p>` : ""}<ul class="reads">${s.read.map((i) => `<li class="${has(i) ? "has" : i === nx ? "now" : ""}">${LEAF(has(i) ? "has" : i === nx ? "now" : "")}<a href="#read-${i}">${R[i].h}</a><span>${R[i].m} min</span></li>`).join("")}</ul>${all ? `<button type="button" class="link" data-lose="${s.read.join()}">I don’t know this after all</button>` : `<button type="button" class="link" data-know="${s.read.join()}">I know this${[...lower].some((i) => !has(i) && !s.read.includes(i)) ? ", and what it stands on" : ""}</button>`}</div>`;
  }
  /** The next reading of a plan with several goals, for whom it is, and what comes next for each of the others. */
  function turn(p) {
    const i = p.order[0];
    if (i === undefined)
      return `<div class="next"><h2>${p.lanes.some((l) => l.state !== "rest" && pending(l).length) ? "Continue with the entries below" : p.lanes.every((l) => l.state === "rest") ? "All of them rest" : p.lanes.some((l) => l.state === "rest") ? "What does not rest is done" : "You are there"}</h2><p><a href="#subjects">Choose what comes now</a></p></div>`;
    const on = p.serves(i),
      why = R.flatMap((r, k) => (p.order.includes(k) && r.n.includes(i) && r.w[i] ? [`You need it for “${r.h}” ${r.w[i]}`] : []))[0];
    const seen = new Set([i]),
      other = p.run
        .filter((l) => !on.includes(l.id))
        .flatMap((l) => {
          const k = p.order.find((k) => l.want.has(k) && R[k].n.every((j) => has(j) || !l.want.has(j)));
          return k === undefined || seen.has(k) ? [] : (seen.add(k), [[l, k]]);
        });
    return `<div class="next"><small>Next, ${hours([i])}</small><p class="for">${on.map((g) => `<span>${dot(g)}${short(g)}</span>`).join("")}</p><h2><a href="#read-${i}">${R[i].h}</a></h2>${why ? `<p>${why}</p>` : ""}<p><a class="btn btn--go" href="#read-${i}">Read it</a> <button type="button" class="link" data-know="${i}">I know this</button></p>${other.length ? `<p class="or">Or go on with</p><ul>${other.map(([l, k]) => `<li>${dot(l.id)}<a href="#read-${k}">${R[k].h}</a></li>`).join("")}</ul>` : ""}</div>`;
  }
  let whole = false;
  /** Every goal is a strand. Strands run side by side, meet where a chapter serves several, and end where a goal is reached. */
  function strands(p) {
    const L = p.run.flatMap((l) => [...p.lanes.filter((x) => x.host === l.id && x !== l && x.state === "within"), l]),
      W = innerWidth < 860 ? Math.min(20, 96 / L.length) : Math.min(30, 200 / L.length),
      X = (l) => 10 + L.indexOf(l) * W,
      wide = 20 + (L.length - 1) * W,
      rows = Plan.rows(R, p),
      out = [];
    let k = 0;
    const strand = (l, from, to) => `<i class="strand" style="left:${X(l)}px;top:${from};bottom:${to};background:${css(ink(l.id))}"></i>`;
    rows.forEach((r, m) => {
      const first = k,
        on = L.filter((l) => r.for.includes(l.id)),
        xs = on.map(X);
      k += r.read.length;
      const lines = L.filter((l) => l.after > first)
        .map((l) => strand(l, m ? "0" : "27px", "0"))
        .join("");
      out.push(
        `<li class="${m ? "" : "now"}">${lines}${on.length > 1 ? `<i class="tie" style="left:${Math.min(...xs) - 9}px;width:${Math.max(...xs) - Math.min(...xs) + 18}px"></i>` : ""}${on.map((l) => `<i class="knob" style="left:${X(l)}px;border-color:${css(ink(l.id))}${m ? "" : `;background:${css(ink(l.id))}`}"></i>`).join("")}<details${m ? "" : " open"}><summary><b>${D.inquiries[r.q].h}</b><span class="sr">for ${list(r.for.map(short))}</span><span class="num">${n(r.read.length, "reading")}</span></summary><ul class="reads">${r.read.map((i) => `<li>${LEAF(i === p.order[0] ? "now" : "")}<a href="#read-${i}">${R[i].h}${r.for.length > 1 ? ` <span class="serves">${p.serves(i).map(dot).join("")}</span>` : ""}</a><span>${R[i].m} min</span></li>`).join("")}</ul></details></li>`,
      );
      L.filter((l) => l.after > first && l.after <= k).forEach((l) =>
        out.push(
          `<li class="end">${L.filter((x) => x.after > k)
            .map((x) => strand(x, "0", "0"))
            .join(
              "",
            )}${strand(l, "0", "50%")}<i class="ripe" style="left:${X(l)}px;background:${css(ink(l.id))}"></i><p><b>${l.h}</b> <span>reached after ${n(l.after, "reading")}, ${hours(p.order.slice(0, l.after))}</span></p></li>`,
        ),
      );
    });
    const few = 14,
      cut = !whole && out.length > few + 4;
    return `<ol class="strands" style="--wide:${wide + 14}px">${(cut ? out.slice(0, few) : out).join("")}</ol>${cut ? `<p><button type="button" class="btn" data-whole>Show all the way, ${n(rows.length - few, "more stage")}</button></p>` : ""}`;
  }
  /** All goals in one tree: each stage once, with the colours of the goals that it serves. */
  function united(p) {
    const L = p.lanes.filter((l) => l.state === "open" || l.state === "within"),
      want = new Set(L.flatMap((l) => l.order)),
      aims = L.flatMap((l) => l.aims);
    const st = Way.stages(R, want, aims).map((s) => ({
        ...s,
        h: D.inquiries[s.q].h,
        for: L.filter((l) => s.read.some((i) => l.want.has(i))).map((l) => l.id),
      })),
      part = {};
    st.forEach((s) => {
      const k = (part[s.q] = (part[s.q] ?? 0) + 1);
      if (k > 1) s.part = k;
    });
    const N = st.length;
    L.forEach((l) =>
      st.push({
        fruit: true,
        q: null,
        h: l.h,
        read: [],
        for: [l.id],
        on: st.slice(0, N).flatMap((s, k) => (s.read.some((i) => l.aims.includes(i)) ? [k] : [])),
      }),
    );
    return { id: "all", aims, want, stages: st, needs: Way.edges(R, st), order: st.flatMap((s) => s.read) };
  }
  function journeys() {
    const p = plan(),
      how = shape === "tree" ? "tree" : "strands",
      total = new Set(p.lanes.filter((l) => l.state !== "rest").flatMap((l) => l.order)),
      d = [...total].filter(has).length;
    const says = {
      reached: (l) => (l.entry !== undefined && !D.entries[l.entry][4] ? last(l) : "You are there."),
      rest: (l) => `Resting. ${n(l.left.length, "reading")} left.`,
      within: (l) => `On the way to ${short(l.host)}, reached with reading ${l.after} of ${p.order.length}.`,
      open: (l) =>
        `${n(l.left.length, "reading")} left, ${hours(l.left)}${p.run.length > 1 ? `. Reached with reading ${l.after} of ${p.order.length}.` : "."}`,
    };
    const lanes = p.lanes
      .map((l, k) => {
        const done = l.order.length - l.left.length;
        return `<li class="${l.state}"><h3>${dot(l.id)}<a href="#to-${l.id}">${l.h}</a></h3><span class="meter"><i style="width:${(100 * done) / Math.max(1, l.order.length)}%;background:${css(ink(l.id))}"></i></span><p>${says[l.state](l)}</p><p>${l.state === "rest" ? `<button type="button" class="link" data-wake="${l.id}">Go on with it</button>` : l.state === "open" && p.lanes.length > 1 ? `<button type="button" class="link" data-rest="${l.id}">Let it rest</button>` : ""}${S.one && l.state === "open" && l !== p.run[0] ? `<button type="button" class="link" data-first="${l.id}">Put it first</button>` : ""}<button type="button" class="link" data-drop="${l.id}">${l.state === "reached" ? "Put it away" : "Leave it"}</button></p></li>`;
      })
      .join("");
    main.innerHTML = `<section class="journey several"><div class="cols"><aside><header><h1>Your journeys</h1><div class="bar" role="img" aria-label="${d} of ${total.size} readings done"><span><i style="width:${(100 * d) / Math.max(1, total.size)}%"></i></span>${total.size ? `${d} of ${total.size} done` : "Nothing is under way"}${p.order.length ? `, ${hours(p.order)} left` : ""}</div></header>${turn(p)}</aside><div class="view"><ul class="lanes">${lanes}</ul><p class="relate">${relate(p)}</p>${
      p.order.length
        ? `<div class="shape">${
            p.run.length > 1
              ? `<span role="group" aria-label="Order">${[
                  ["", "By turns"],
                  ["one", "One after the other"],
                ]
                  .map(([k, t]) => `<button type="button" data-order="${k}" aria-pressed="${!!k === S.one}">${t}</button>`)
                  .join("")}</span>`
              : ""
          }${
            p.order.length
              ? `<span role="group" aria-label="Show as">${[
                  ["strands", "Strands"],
                  ["tree", "Tree"],
                ]
                  .map(([k, t]) => `<button type="button" data-shape="${k}" aria-pressed="${k === how}">${t}</button>`)
                  .join("")}</span>`
              : ""
          }</div>`
        : ""
    }<div class="pane" id="pane"></div><p><a class="btn" href="#subjects">Add something beside them</a></p></div></div></section>`;
    const pane = $("#pane");
    if (!p.order.length) return;
    if (how === "tree") {
      const u = united(p);
      if (!u.stages[chosen]) chosen = null;
      pane.innerHTML = tree(u, { chosen, room: pane.clientWidth });
      lit(u, chosen);
      placeTree(pane, u);
    } else pane.innerHTML = strands(p);
  }
  let chosen = null,
    shape = null,
    shown = null;
  function journey(g, draft) {
    const o = goal(g);
    if (!o) return lost();
    if (shown !== g) ((chosen = null), (shape = null), (shown = g));
    const l = left(o),
      d = o.order.length - l.length,
      nx = next(o),
      narrow = innerWidth < 860;
    const how = shape === "tree" || shape === "list" ? shape : narrow || o.stages.length > 24 ? "list" : "tree";
    if (chosen !== null && !o.stages[chosen]) chosen = null;
    const at = chosen ?? o.stages.findIndex((s) => s.read.includes(nx));
    const side = draft
      ? `<div class="next"><h2>${o.order.length ? `${n(l.length, "reading")}, ${hours(l)}` : "No reading leads here yet"}</h2><p>${d ? `You have ${d} of the ${o.order.length} already.` : `These are the steps recorded in the library.`} ${l.length ? "Do you know some of it? Choose a stage and say so: what it stands on then counts too." : ""}</p>${l.length || o.entry !== undefined ? `<p>${begin(g, l)}</p>${joins(g) ? `<p>${joins(g)}</p>` : ""}` : ""}${last(o)}</div>`
      : card(o);
    main.innerHTML = `<section class="journey"><div class="cols"><aside><header><div><small>${draft ? "I want to get here" : "Your journey to"}</small><h1>${o.h}</h1></div><div class="bar" role="img" aria-label="${d} of ${o.order.length} readings done"><span><i style="width:${(100 * d) / Math.max(1, o.order.length)}%"></i></span>${d} of ${o.order.length} done${l.length ? `, ${hours(l)} left` : ""}</div></header>${warning(o)}${side}${at >= 0 && (chosen !== null || draft) && !narrow && how !== "tree" ? stage(o, at) : ""}${!draft ? `<div class="others"><p><a href="#subjects">Study something beside it</a></p><p><button type="button" class="link" data-drop="${g}">Leave this journey</button></p></div>` : ""}</aside><div class="view">${
      `<div class="shape" role="group" aria-label="Show as">${[
            ["tree", "Tree"],
            ["list", "List"],
          ]
            .map(([k, t]) => `<button type="button" data-shape="${k}" aria-pressed="${k === how}">${t}</button>`)
            .join("")}</div>`
    }<div class="pane" id="pane"></div></div></div></section>`;
    const pane = $("#pane");
    pane.innerHTML = how === "tree" ? tree(o, { chosen, room: pane.clientWidth }) : rails(o, narrow ? chosen : (chosen ?? -1));
    if (how === "tree") {
      lit(o, chosen);
      placeTree(pane, o, draft ? at : null);
    }
  }
  function placeTree(pane, o, fallback = null) {
    pane.classList.add("tree-pane");
    const at = chosen ?? fallback;
    if (at !== null && (o.id !== "all" || o.stages[at]?.read.length)) {
      if (innerWidth < 860) pane.insertAdjacentHTML("beforebegin", stage(o, at));
      else $("aside").insertAdjacentHTML("beforeend", stage(o, at));
    }
    const node = pane.querySelector('.stage[aria-pressed="true"]') ?? pane.querySelector(".stage.now");
    if (!node) {
      pane.scrollLeft = (pane.scrollWidth - pane.clientWidth) / 2;
      return;
    }
    const box = node.getBoundingClientRect(), frame = pane.getBoundingClientRect();
    pane.scrollLeft += box.left + box.width / 2 - frame.left - pane.clientWidth / 2;
    pane.scrollTop += box.top + box.height / 2 - frame.top - pane.clientHeight / 2;
  }
  /** What the chosen stage stands on, and what stands on it, in a stronger line. */
  function lit(o, k) {
    if (k === null || k < 0) return;
    const on = new Set(),
      up = new Set();
    const down = (j) => o.needs[j].forEach((i) => (on.add(`${i}-${j}`), down(i)));
    down(k);
    on.forEach((e) => $(`[data-e="${e}"]`)?.classList.add("lit"));
    const keepS = new Set([k, ...[...on].flatMap((e) => e.split("-").map(Number))]);
    $$(".stage").forEach((b) => b.classList.toggle("dim", !keepS.has(+b.dataset.k)));
  }

  /** The same journey from the first stage to the goal, with a rail for each line that is still open. */
  function rails(o, k0) {
    const nx = next(o),
      N = o.stages.length,
      lane = [],
      openTo = [],
      paths = [],
      most = innerWidth < 860 ? 70 : 170;
    const lastUse = o.stages.map((_, k) => Math.max(k, ...o.needs.flatMap((l, i) => (l.includes(k) ? [i] : []))));
    for (let k = 0; k < N; k++) {
      openTo.forEach((s, x) => {
        if (s !== null && lastUse[s] <= k) openTo[x] = null;
      });
      let x = openTo.findIndex((s) => s === null || s === undefined);
      if (x < 0) x = openTo.length;
      lane[k] = x;
      openTo[x] = lastUse[k] > k ? k : null;
    }
    const wide = Math.max(...lane) + 1,
      LW = Math.min(13, most / wide),
      X = (k) => 10 + lane[k] * LW;
    const seg = (k) => o.needs[k].map((j) => ({ j, k }));
    const row = (k) => {
      let p = "";
      for (let i = 0; i < N; i++)
        for (const e of seg(i)) {
          const c = state(o.stages[e.j], nx) === "has" ? "has" : "";
          if (e.j < k && k < e.k) p += `<path class="${c}" d="M${X(e.j)} 0V100"/>`;
          if (e.j === k) p += `<path class="${c}" d="M${X(k)} 30V100"/>`;
          if (e.k === k) p += `<path class="${c}" d="M${X(e.j)} 0C${X(e.j)} 16 ${X(k)} 8 ${X(k)} 28"/>`;
        }
      return p;
    };
    return `<ol class="rails" style="--rail:${wide * LW + 14}px">${o.stages.map((s, k) => `<li class="${state(s, nx)} ${s.fruit ? "goal" : ""}"><svg viewBox="0 0 ${wide * LW + 14} 100" preserveAspectRatio="none" aria-hidden="true">${row(k)}</svg><span class="knot" style="left:${X(k)}px"></span><button type="button" data-k="${k}" aria-expanded="${k === k0}"><b>${name(s)}</b><span>${s.read.length ? leaves(s.read, nx) : ""}</span></button>${k === k0 ? stage(o, k) : ""}</li>`).join("")}</ol>`;
  }

  function subject(id) {
    const g = `subject-${id}`,
      o = goal(g),
      t = D.subjects.findIndex((x) => x.id === id),
      T = D.subjects[t];
    if (!T) return lost();
    if (!o) {
      main.innerHTML = `<section><h1>${esc(T.title)}</h1><p>Nothing is written here yet.</p></section>`;
      return;
    }
    const own = o.aims,
      beside = R.filter((r) => r.t === t).length - own.length,
      d = own.filter(has).length,
      on = S.goals.includes(g),
      i = next(o);
    const qs = [...new Set(o.stages.flatMap((s) => (s.q !== null && D.inquiries[s.q].t === t ? [s.q] : [])))];
    const shelf = T.title;
    main.innerHTML = `<section class="hero hero--subject"><div><h1>${esc(T.title)}</h1><p class="lead">${n(own.length, "reading")} in ${n(qs.length, "chapter")}, ${hours(own)}.${o.order.length > own.length ? ` ${o.order.length - own.length} more ${o.order.length - own.length === 1 ? "comes on the way." : "come on the way, mostly from other subjects."}` : ""}${beside ? ` ${beside} can wait.` : ""}</p>${i !== undefined ? `<p><button type="button" class="btn btn--go" data-go="${g}">${on ? "Go on" : "Start from the beginning"}</button></p><p class="quiet">${on || d ? "Next" : "First"}: ${R[i].h}</p>` : "<p>You have all of it.</p>"}</div><figure><a href="#to-${g}">${tree(o, { small: true })}<span class="get">See it as a tree</span></a></figure></section>
      <section><h2>The chapters, in an order you can follow</h2><ol class="chapters">${qs
        .map((q) => {
          const l = R.flatMap((r, i) => (r.q === q ? [i] : [])).sort(
            (a, b) => (o.order.indexOf(a) + 1 || 999) - (o.order.indexOf(b) + 1 || 999),
          );
          return `<li><details${l.includes(i) ? " open" : ""}><summary><b>${D.inquiries[q].h}</b><span class="q">${D.inquiries[q].q}</span>${leaves(l, i)}</summary><ul class="reads">${l.map((i2) => `<li class="${has(i2) ? "has" : ""}">${LEAF(has(i2) ? "has" : i2 === i ? "now" : "")}<a href="#read-${i2}">${R[i2].h}</a><span>${o.want.has(i2) ? "" : "can wait, "}${R[i2].m} min</span></li>`).join("")}</ul></details><a class="get" href="#to-question-${D.inquiries[q].id}">Get here</a></li>`;
        })
        .join("")}</ol></section>
      <section><h2>${esc(T.title)}, to look things up</h2><label class="ask">${GLASS}<span class="sr">Look something up in ${esc(T.title)}</span><input id="q" type="search" placeholder="A name or a word" autocomplete="off"></label><div id="hits" aria-live="polite"></div>${bar(t, null)}${fields(t)}</section>`;
    typing(shelf);
  }
  // ── To look things up ──────────────────────────────────────────────────
  const KINDS = {
    representation: "Representation",
    statement: "Theorem",
    definition: "Definition",
    technique: "Technique",
    object: "Example",
    construction: "Construction",
  };
  const theme = (f) => `#theme-${D.families[f][2]}`,
    sid = (t) => (t === null ? "all" : D.subjects[t].id);
  const LETTERS = [..."ABCDEFGHIJKLMNOPQRSTUVWXYZ"];
  /** The letters, for everything or for one subject. */
  const bar = (t, on) => {
    const there = new Set(Ref.of(D, t).map((h) => h.l));
    return `<nav class="az" aria-label="A to Z">${LETTERS.map((l) => (there.has(l) ? `<a href="#az-${sid(t)}-${l}"${l === on ? ' aria-current="page"' : ""}>${l}</a>` : `<span>${l}</span>`)).join("")}</nav>`;
  };
  const fields = (t) =>
    `<div class="fields">${Ref.contents(D, t)
      .map(
        (p) =>
          `<section><h3>${esc(p.h)}</h3><ul>${p.themes.map((x) => `<li><a href="${theme(x.f)}">${esc(x.text)}</a> <span>${x.n}</span></li>`).join("")}</ul>${p.chapters.length ? `<p class="quiet">Told from the beginning in ${list(p.chapters.map((q) => `<a href="#to-question-${D.inquiries[q].id}">${D.inquiries[q].h}</a>`))}</p>` : ""}</section>`,
      )
      .join("")}</div>`;
  /** What stands at the head of each page of the reference: how it is ordered, and of what. */
  function shelf(how, t, l = "A") {
    const opts = [["all", "All subjects"], ...D.subjects.flatMap((x, k) => (D.themes.some((y) => y[0] === k) ? [[x.id, x.title]] : []))];
    return `<div class="shelf"><h1>Reference</h1><div class="shape"><a class="pill" href="#az-${sid(t)}-${l}"${how === "az" ? ' aria-current="page"' : ""}>A to Z</a><a class="pill" href="#themes-${sid(t)}"${how === "themes" ? ' aria-current="page"' : ""}>By theme</a><label><span class="sr">Subject</span><select data-shelf="${how}" data-letter="${l}">${opts.map(([id, x]) => `<option value="${id}"${id === sid(t) ? " selected" : ""}>${esc(x)}</option>`).join("")}</select></label></div><label class="ask">${GLASS}<span class="sr">Look something up</span><input id="q" type="search" placeholder="A name or a word" autocomplete="off"></label><div id="hits" aria-live="polite"></div></div>`;
  }
  const tOf = (id) => {
    const t = D.subjects.findIndex((x) => x.id === id);
    return t < 0 ? null : t;
  };
  const look = (t) => typing(t === null ? null : D.entries.find((e) => D.families[e[7]][1] === t)?.[3]);
  function az(id) {
    const m = /^(.*)-([A-Z])$/.exec(id) ?? [0, id, "A"],
      t = tOf(m[1]),
      all = Ref.of(D, t),
      l = all.some((h) => h.l === m[2]) ? m[2] : all.find((h) => h.l !== "#")?.l,
      E = D.entries;
    const heads = all.filter((h) => h.l === l),
      two = (h) => {
        const x = flat(h.text).replace(/[^\p{L}\p{N}]/gu, "");
        return /^\p{L}{2}/u.test(x) ? x.slice(0, 2) : l.toLowerCase();
      },
      groups = [];
    heads.forEach((h) => {
      const k = two(h);
      let g = groups.find((x) => x.k === k);
      if (!g) groups.push((g = { k, l: [] }));
      g.l.push(h);
    });
    const link = (i, x) => `<a href="#entry-${i}"${E[i][2] === "definition" ? ' class="def"' : ""}>${esc(x)}</a>`;
    const row = (h) => {
      const main_ = h.themes.length
        ? `<a class="top" href="${theme(h.themes[0])}">${esc(h.text)}</a> <span>theme</span>`
        : h.own.length
          ? link(h.own[0], h.text)
          : `<b>${esc(h.text)}</b>`;
      const more = [
          ...h.themes
            .slice(1)
            .map(
              (f) =>
                `<a class="top" href="${theme(f)}">${esc(D.families[f][0])}</a> <span>theme in ${esc(D.subjects[D.families[f][1]]?.title ?? "Techniques")}</span>`,
            ),
          ...h.own.slice(h.themes.length ? 0 : 1).map((i) => `${link(i, h.text)} <span>${esc(E[i][3])}</span>`),
          ...h.under.map((i) => link(i, E[i][1])),
        ],
        few = more.length <= 4;
      return `<li>${main_}${more.length ? (few ? `<ul>${more.map((x) => `<li>${x}</li>`).join("")}</ul>` : `<details><summary>${more.length} entries</summary><ul>${more.map((x) => `<li>${x}</li>`).join("")}</ul></details>`) : ""}</li>`;
    };
    const cap = (k) => k[0].toUpperCase() + k.slice(1),
      big = heads.length > 40,
      n0 = LETTERS.filter((x) => all.some((h) => h.l === x)),
      at = n0.indexOf(l);
    main.innerHTML = `<section>${shelf("az", t, l)}${bar(t, l)}${big ? `<nav class="az az--two" aria-label="Within ${l}">${groups.map((g) => `<button type="button" data-jump="${g.k}">${cap(g.k)}</button>`).join("")}</nav>` : ""}<h2 class="letter">${l}</h2>${big ? groups.map((g) => `<section class="syl"><h3 id="syl-${g.k}" tabindex="-1">${cap(g.k)}</h3><ul class="index">${g.l.map(row).join("")}</ul></section>`).join("") : `<ul class="index">${heads.map(row).join("")}</ul>`}<p class="turn">${at > 0 ? `<a class="btn" href="#az-${sid(t)}-${n0[at - 1]}">${n0[at - 1]}</a>` : ""} ${at < n0.length - 1 ? `<a class="btn" href="#az-${sid(t)}-${n0[at + 1]}">${n0[at + 1]}</a>` : ""}</p></section>`;
    look(t);
  }
  function themes(id) {
    const t = tOf(id),
      tech = D.families.findIndex((f) => f[1] < 0);
    main.innerHTML = `<section>${shelf("themes", t)}${
      t !== null
        ? `<h2 class="letter">${esc(D.subjects[t].title)}</h2>${fields(t)}<p><a class="btn" href="#subject-${id}">Study it from the beginning</a></p>`
        : `<div class="fields">${D.subjects
            .map((x, k) => [x, Ref.contents(D, k), k])
            .filter(([, c]) => c.length)
            .map(
              ([x, c]) =>
                `<section><h3><a href="#themes-${x.id}">${esc(x.title)}</a></h3><p>${c.map((p) => esc(p.h)).join(", ")}</p></section>`,
            )
            .join("")}<section><h3><a href="${theme(tech)}">Techniques</a></h3><p>What one can try, in any subject</p></section></div>`
    }</section>`;
    look(t);
  }
  function oneTheme(c) {
    const f = D.families.findIndex((x) => x[2] === c);
    if (f < 0) return lost();
    const [name, t] = D.families[f],
      l =
        t < 0
          ? D.entries.flatMap((e, i) => (e[7] === f ? [i] : [])).sort((a, b) => Ref.sort(D.entries[a][1], D.entries[b][1]))
          : Ref.theme(D, f),
      C = t < 0 ? [] : Ref.contents(D, t),
      seq = C.flatMap((p) => p.themes),
      k = seq.findIndex((x) => x.f === f),
      P = C.find((p) => p.themes.some((x) => x.f === f));
    main.innerHTML = `<article class="read"><p class="crumbs"><a href="#themes-all">Reference</a>${t < 0 ? "" : ` / <a href="#themes-${D.subjects[t].id}">${esc(D.subjects[t].title)}</a>${P ? ` / ${esc(P.h)}` : ""}`}</p><h1>${esc(name)}</h1><p class="quiet">${n(l.length, "entry").replace("entrys", "entries")}${t < 0 ? "" : ", each after those of this theme that it needs"}</p><ul class="entries">${l
      .map((i) => {
        const e = D.entries[i];
        return `<li><a href="#entry-${i}"${e[2] === "definition" ? ' class="def"' : e[1].endsWith("…") ? ' class="faint"' : ""}>${esc(e[1])}</a>${e[2] === "statement" ? "" : `<span>${KINDS[e[2]]}</span>`}</li>`;
      })
      .join(
        "",
      )}</ul>${k >= 0 ? `<p class="turn">${k ? `<a class="btn" href="${theme(seq[k - 1].f)}">${esc(seq[k - 1].text)}</a>` : ""} ${k < seq.length - 1 ? `<a class="btn" href="${theme(seq[k + 1].f)}">${esc(seq[k + 1].text)}</a>` : ""}</p>` : ""}</article>`;
  }
  function entry(i) {
    const e = D.entries[i];
    if (!e) return lost();
    const f = e[7],
      [name, t] = D.families[f],
      l = t < 0 ? [] : Ref.theme(D, f),
      k = l.indexOf(i),
      up = D.entries.flatMap((x, j) => (x[8].includes(i) && !x[1].endsWith("…") ? [j] : [])),
      told = e[4] ? R[e[5][0]] : null,
      g = `entry-${i}`,
      o = goal(g),
      P = t < 0 ? null : Ref.contents(D, t).find((p) => p.themes.some((x) => x.f === f));
    main.innerHTML = `<article class="read"><p class="crumbs"><a href="#themes-all">Reference</a>${t < 0 ? "" : ` / <a href="#themes-${D.subjects[t].id}">${esc(D.subjects[t].title)}</a>`}${P ? ` / ${esc(P.h)}` : ""} / <a href="${theme(f)}">${esc(name)}</a></p><small>${KINDS[e[2]]}</small><h1>${esc(e[1])}</h1>
      <div class="sheet">${warning(o)}<p><a class="btn" href="/atom/${e[0]}" target="_blank" rel="noopener">Open the entry</a></p></div>
      <p>${o ? `<a class="btn btn--go" href="#to-${g}">Get here</a> <span class="then">${left(o).length ? `${n(left(o).length, "reading")}, ${hours(left(o))}` : o.order.length ? "You have finished the readings" : "No reading leads here yet"}</span>` : "No reading leads here yet."}</p>${told ? `<p>Told in <a href="#read-${e[5][0]}">${told.h}</a></p>` : ""}<p><a href="#land-${i}">See where it stands in the library</a></p>
      ${
        up.length
          ? `<h2>It is used in</h2><ul>${up
              .slice(0, 7)
              .map((j) => `<li><a href="#entry-${j}">${esc(D.entries[j][1])}</a></li>`)
              .join("")}</ul>${
              up.length > 7
                ? `<details><summary>${up.length - 7} more</summary><ul>${up
                    .slice(7, 120)
                    .map((j) => `<li><a href="#entry-${j}">${esc(D.entries[j][1])}</a></li>`)
                    .join("")}</ul></details>`
                : ""
            }`
          : ""
      }
      ${k >= 0 && l.length > 1 ? `<h2>${esc(name)}</h2><p class="turn">${k ? `<a href="#entry-${l[k - 1]}">${esc(D.entries[l[k - 1]][1])}</a>` : "<span></span>"}${k < l.length - 1 ? `<a href="#entry-${l[k + 1]}">${esc(D.entries[l[k + 1]][1])}</a>` : ""}</p>` : ""}</article>`;
  }
  /** The start page, with one entry shown where it stands. */
  function land(i) {
    start();
    const w = wood.where.get(`e${i}`);
    if (!w) return;
    mount.show({ had: has, found: [`e${i}`] });
    mount.path = [];
    mount.deep = 0;
    mount.go(w.slice(0, 3), 2600);
    if (innerWidth < 860) requestAnimationFrame(() => $("#demo").scrollIntoView({ block: "center" }));
  }
  function question(id) {
    const q = D.inquiries.findIndex((x) => x.id === id);
    if (q < 0) return lost();
    location.replace(`#to-question-${id}`);
  }

  function read(i) {
    const r = R[i];
    if (!r) return lost();
    const several = S.goals.length > 1,
      pl = several && plan(),
      seq = several && new Set(pl.lanes.filter((l) => l.state !== "rest").flatMap((l) => l.order)),
      o = several
        ? { h: list(pl.lanes.filter((l) => l.state !== "rest" && l.want.has(i)).map((l) => l.h)), order: [...seq], want: seq }
        : cur(),
      on = o?.want.has(i),
      pre = [...Way.below(R, [i])].filter((j) => j !== i && !has(j));
    const after = !on ? undefined : several ? pl.order.find((k) => k !== i) : o.order.find((k) => k !== i && !has(k)),
      up = R.flatMap((x, k) => (x.n.includes(i) ? [k] : [])).slice(0, 5);
    const pos = on ? o.order.indexOf(i) + 1 : 0;
    main.innerHTML = `${on ? `<div class="strip"><a href="#journey"><span>To <b>${o.h}</b></span><span class="dots">${(several ? pl.order.slice(0, 24) : o.order).map((k) => `<i class="${has(k) ? "has" : ""}${k === i ? " here" : ""}"></i>`).join("")}</span><span>${several ? `${pl.order.length} left in all` : `${o.order.filter(has).length} of ${o.order.length}`}</span></a></div>` : pre.length ? `<div class="strip"><span>It stands on ${n(pre.length, "reading")} you may not know yet.</span> <a class="get" href="#to-reading-${i}">Get here</a></div>` : ""}
      <article class="read"><p class="crumbs"><a href="#subject-${D.subjects[r.t].id}">${esc(D.subjects[r.t].title)}</a> / <a href="#to-question-${D.inquiries[r.q].id}">${D.inquiries[r.q].h}</a></p><h1>${r.h}</h1>
      <div class="sheet">${r.a ? `<p>After this reading you can ${r.a}.</p>` : ""}${r.d ? `<p><a class="btn" href="/read/${r.d}" target="_blank" rel="noopener">Open the text</a></p>` : "<p>This reading is forthcoming.</p>"}</div>
      <footer><p>${has(i) ? '<span class="tick">You have done this one.</span> ' : ""}${after !== undefined ? `<button type="button" class="btn btn--go" data-done="${i}" data-then="read-${after}">Done, go on</button> <span class="then">Next${several ? `, for ${list(pl.serves(after).map(short))}` : ""}: ${R[after].h}</span>` : `<button type="button" class="btn btn--go" data-done="${i}" data-then="${on ? "journey" : `read-${i}`}">Done</button>`}</p>
      ${up.length ? `<h2>It leads to</h2><ul>${up.map((k) => `<li><a href="#read-${k}">${R[k].h}</a></li>`).join("")}</ul>` : ""}</footer></article>`;
  }
  function more() {
    const L = [
      ["The page of the day", "/", "A picture to play with and a story, new each day."],
      ["What next?", "/next", "Place yourself and practise what you have learned."],
      ["Your account", "/account", "Keep your work across devices."],
      ["The map", "/map", "All of mathematics in the plan as one plant from above."],
      ["What rests on what", "/views/rests-on", "Every reading as a mountain."],
      ["What throws light on what", "/views/throws-light-on", "A town at night."],
      ["Techniques", "/techniques", "What one can try when one sees something."],
      ["Every name there is", "/library", "The families of the catalogue."],
    ];
    main.innerHTML = `<section><h1>Look around</h1><p class="lead">When you want to wander and have no goal.</p></section><section><h2>Ideas that run through several subjects</h2><ul class="ideas">${D.ideas.map((x) => `<li><a href="#to-idea-${x.id}"><b>${x.h}</b><span>${x.q}</span></a></li>`).join("")}</ul></section><section><h2>Pictures and stories</h2><ul class="ideas">${L.map(([t, u, a]) => `<li><a href="${u}" target="_blank" rel="noopener"><b>${t}</b><span>${a}</span></a></li>`).join("")}</ul></section>`;
  }
  const lost = () => {
    main.innerHTML = '<section><h1>There is nothing here</h1><p><a href="#start">Back to the start</a></p></section>';
  };

  function go() {
    let h = location.hash.slice(1) || "start";
    // Links from the library survive changes to the order of the catalogue.
    if (h.startsWith("atom-")) h = "to-entry-" + D.entries.findIndex((e) => e[0] === h.slice(5));
    if (h.startsWith("text-")) h = "to-reading-" + R.findIndex((r) => r.d === h.slice(5));
    const [a, ...b] = h.split("-"),
      id = b.join("-");
    const at =
      {
        start: "start",
        subjects: "subjects",
        subject: "subjects",
        journey: "journey",
        find: "find",
        more: "more",
        reference: "reference",
        az: "reference",
        themes: "reference",
        theme: "reference",
        entry: "reference",
        land: "start",
      }[a] ?? "";
    if (
      !/^[a-zA-Z0-9._-]+$/.test(h) ||
      !Object.hasOwn(
        {
          start: 1,
          more: 1,
          subjects: 1,
          subject: 1,
          question: 1,
          read: 1,
          to: 1,
          journey: 1,
          find: 1,
          entry: 1,
          land: 1,
          reference: 1,
          az: 1,
          themes: 1,
          theme: 1,
        },
        a,
      )
    ) {
      frame("");
      close();
      return lost();
    }
    frame(at);
    tray();
    close();
    ({
      start,
      more,
      reference: () => themes("all"),
      az: () => az(id),
      themes: () => themes(id),
      theme: () => oneTheme(id),
      entry: () => entry(+id),
      land: () => land(+id),
      subjects: () => {
        main.innerHTML = `<section><h1>Subjects</h1><p class="lead">Each begins with nothing but school mathematics. Start brings you to the first reading.</p>${tiles()}<p class="quiet">Still to come: ${D.subjects
          .filter((x) => !x.n)
          .map((x) => esc(x.title))
          .join(", ")}.</p></section>`;
      },
      subject: () => subject(id),
      question: () => question(id),
      read: () => read(+id),
      to: () => journey(id, true),
      journey: () => {
        const o = cur();
        if (S.goals.length > 1) journeys();
        else if (o) journey(o.id);
        else
          main.innerHTML = `<section><h1>No journey yet</h1><p class="lead">Choose where you want to get, and it grows here.</p><p><a class="btn btn--go" href="#start">Choose a goal</a></p></section>`;
      },
      find: () => {
        main.innerHTML = `<section><h1>Find anything</h1><label class="ask">${GLASS}<span class="sr">Words</span><input id="q" type="search" placeholder="A theorem, a definition, a question" autocomplete="off"></label><div id="hits" aria-live="polite"></div></section>`;
        typing();
        $("#q").focus();
      },
    })[a]?.() ?? 0;
    if (h !== from) {
      scrollTo(0, 0);
      if (from !== null && a !== "find") main.focus({ preventScroll: true });
    }
    from = h;
  }
  /** Draws the same page again where it stands. */
  const again = () => {
    const y = scrollY;
    journey.kept = true;
    go();
    journey.kept = false;
    scrollTo(0, y);
  };
  listen("hashchange", go);
  let was = innerWidth;
  listen("resize", () => {
    if (Math.abs(innerWidth - was) > 30) {
      was = innerWidth;
      again();
    }
  });
  listen("keydown", (e) => {
    if (
      ((e.metaKey || e.ctrlKey) && e.key === "k") ||
      (e.key === "/" && !/INPUT|TEXTAREA/.test(root.getRootNode().activeElement.tagName))
    ) {
      e.preventDefault();
      location.hash = "find";
    }
  });
  root.addEventListener("change", (e) => {
    const d = e.target.dataset;
    if (d.shelf) location.hash = d.shelf === "az" ? `az-${e.target.value}-${d.letter}` : `themes-${e.target.value}`;
  });
  root.addEventListener("click", (e) => {
    const b = e.target.closest("button");
    if (!b) return;
    const d = b.dataset;
    if (d.k !== undefined) {
      chosen = chosen === +d.k ? null : +d.k;
      again();
      $(`button[data-k="${d.k}"]`)?.focus({ preventScroll: true });
      if (innerWidth < 860 && $(".tree-pane")) $(".view .shape")?.scrollIntoView({ block: "start" });
    }
    if (d.jump) {
      const h = $(`#syl-${d.jump}`);
      h.scrollIntoView({ block: "start" });
      h.focus({ preventScroll: true });
    }
    if (d.shape) {
      shape = d.shape;
      chosen = null;
      again();
      $(`[data-shape="${shape}"]`)?.focus({ preventScroll: true });
      $(".view .shape")?.scrollIntoView({ block: "nearest" });
    }
    const to = () => {
      keep();
      chosen = null;
      whole = false;
      if (location.hash === "#journey") (again(), scrollTo(0, 0));
      else location.hash = "journey";
    };
    if (d.pick) {
      picked = picked.includes(d.pick) ? picked.filter((x) => x !== d.pick) : [...picked, d.pick];
      if (b.closest(".tiles")) {
        again();
        $(`.plus[data-pick="${d.pick}"]`)?.focus({ preventScroll: true });
      } else tray();
    }
    if (d.unpick !== undefined) {
      picked = [];
      again();
    }
    if (d.together !== undefined) {
      S.goals = [...new Set([...S.goals, ...picked])];
      picked = [];
      to();
    }
    if (d.only) {
      S.rest = S.goals.filter((x) => x !== d.only);
      S.goals = [d.only, ...S.rest];
      to();
    }
    if (d.rest) {
      S.rest = [...S.rest, d.rest];
      keep();
      again();
    }
    if (d.wake) {
      S.rest = S.rest.filter((x) => x !== d.wake);
      keep();
      again();
    }
    if (d.first) {
      S.goals = [d.first, ...S.goals.filter((x) => x !== d.first)];
      keep();
      again();
    }
    if (d.order !== undefined) {
      S.one = !!d.order;
      keep();
      again();
    }
    if (d.whole !== undefined) {
      whole = true;
      again();
    }
    if (d.know) {
      give([...Way.below(R, d.know.split(",").map(Number))], "known");
      again();
    }
    if (d.lose) {
      take(d.lose.split(",").map(Number));
      again();
    }
    if (d.go) {
      if (!S.goals.includes(d.go)) S.goals = [...S.goals, d.go];
      S.rest = S.rest.filter((x) => x !== d.go);
      picked = picked.filter((x) => x !== d.go);
      to();
    }
    if (d.drop) {
      S.goals = S.goals.filter((x) => x !== d.drop);
      S.rest = S.rest.filter((x) => x !== d.drop);
      delete S.inks[d.drop];
      if (S.goals.length === 1) S.rest = [];
      keep();
      again();
    }
    if (d.met !== undefined) {
      const k = +d.met,
        has = !S.met.has(k);
      say((s) => {
        s.says[D.entries[k][0]] = { has, at: Date.now() };
      });
      if (has) S.met.add(k);
      else S.met.delete(k);
      again();
    }
    if (d.done) {
      give([+d.done], "done");
      if (location.hash === `#${d.then}`) again();
      else location.hash = d.then;
    }
  });

  (async () => {
    try {
      const study = answers().length || said().far || said().from !== null ? data().catch(() => null) : null;
      const r = await fetch("/way-data.json", { signal }),
        rd = r.body.getReader(),
        bits = [];
      let k = 0;
      for (;;) {
        const { done, value } = await rd.read();
        if (done) break;
        bits.push(value);
        k += value.length;
        const g = $("#got");
        if (g) g.textContent = Math.round(k / 1024);
      }
      D = JSON.parse(await new Blob(bits).text());
      placement = await study;
      if (signal.aborted) return;
      R = D.readings;
      const minutes = new Map(placement?.readings.map((r) => [r.id, r.minutes]));
      R.forEach((r) => (r.m = minutes.get(r.id) ?? r.m));
      restore();
      Ref.made = Ref.sizes = null;
      Grove.last = null;
      const e = (w) => D.entries.findIndex((x) => x[4] && w.test(x[1]));
      D.tries = [
        ["question-sylow", "Sylow’s theorems"],
        [`entry-${e(/^The spectral theorem for real/)}`, "the spectral theorem"],
        ["idea-measured", ""],
        ["question-unique-factorisation", "unique factorisation"],
        [`entry-${e(/^The first isomorphism theorem$/)}`, "the first isomorphism theorem"],
      ]
        .filter(([g]) => goal(g))
        .map(([g, t]) => [g, t || goal(g).h]);
      go();
    } catch (x) {
      if (signal.aborted) return;
      console.error(x);
      main.innerHTML =
        "<section><h1>The library could not be fetched</h1><p>Load the page again or <a href='/library'>browse by subject</a>.</p></section>";
    }
  })();
  const off = onDone(() => {
    if (R) {
      restore();
      again();
    }
  });
  return () => {
    off();
    life.abort();
    close();
    root.remove();
  };
}
