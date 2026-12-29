import { Way } from "./way.js";
import { centreTree, nodeTitle, treeTools, watchTitles } from "./tree.js";
import { Plan } from "./plan.js";
import { Ref } from "./ref.js";
import { KINDS } from "./reference.js";
import { referenceRoute } from "../../lib/search/kinds";
import { Grove, plant } from "./grove.js";
import { library } from "./resume.js";
import { makeJourney } from "./journey.js";
import { say } from "../../lib/study/next";
import { onDone } from "../../lib/study/drilled";
import { VIEWS, viewNames } from "../../lib/views/types";

export function mountWay(root) {
  // Old bookmarks to today's story must work even when the catalogue is unavailable.
  function dailyStory() {
    if (location.pathname !== "/" || location.hash !== "#story") return false;
    location.replace("/day#story");
    return true;
  }
  if (dailyStory()) return;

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
  let S, topics, has, keep, restore, goal, planOf, plan, finalSteps, pending;
  let left, next, css, ink, dot, LEAF, leaves, state, tree, name, united;
  const titles = watchTitles(root, signal);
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
  // ── Goals: subject-x, question-x, idea-x, reading-12, entry-345 ────────
  /** Everything that could be read now, one from each stage. */
  const open = (o) =>
    o.stages.flatMap((s) => {
      const i = s.read.find((i) => !has(i));
      return i !== undefined && Way.before(R[i]).every((j) => has(j) || !o.want.has(j)) ? [i] : [];
    });
  const hours = (l) => {
    const m = l.reduce((a, i) => a + R[i].m, 0);
    if (!m) return "at your own pace";
    return m < 60 ? `${m} minutes` : m < 90 ? "about an hour" : `about ${Math.round(m / 60)} hours`;
  };
  const n = (k, w) => `${k} ${w}${k === 1 ? "" : "s"}`;
  const cur = () => S.goals[0] && goal(S.goals[0]);
  // ── Several goals in one plan ──────────────────────────────────────────
  const short = (g) => goal(g).h;
  const list = (l) => (l.length < 2 ? l.join("") : `${l.slice(0, -1).join(", ")} and ${l.at(-1)}`);
  /** What the goals have to do with one another, in a sentence or two. */
  const relate = (p) => {
    const out = p.lanes
        .filter((l) => l.state === "within")
        .map((l) => `${l.h} lies wholly on the way to ${short(l.host)}, so it costs nothing extra.`),
      k = p.shared.filter((i) => p.run.filter((l) => l.want.has(i)).length > 1).length;
    if (p.run.length === 2)
      out.push(
        k
          ? `${n(k, "step")} ${k === 1 ? "serves" : "serve"} both, and you read ${k === 1 ? "it" : "them"} once.`
          : "They have no step in common.",
      );
    if (p.run.length > 2)
      out.push(
        k
          ? `${n(k, "step")} ${k === 1 ? "serves" : "serve"} more than one of them, and you read ${k === 1 ? "it" : "each"} once.`
          : "No two of them have a step in common.",
      );
    if (p.run.length > 3 && !S.one)
      out.push(
        `With ${p.run.length} at once each has to wait for the others, up to ${wait(p)} steps. If you let some rest, the others come sooner.`,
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
  // ── Frame ──────────────────────────────────────────────────────────────
  const GLASS = `<svg viewBox="0 0 24 24" width="18" height="18" aria-hidden="true"><path d="M16.5 10.5a6 6 0 1 1-12 0a6 6 0 0 1 12 0M15 15l5 5" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round"/></svg>`;
  const readHref = (i) => R[i].href;
  const kindOf = (i) => R[i].kind[0].toUpperCase() + R[i].kind.slice(1);
  const info = (i) => [kindOf(i), D.subjects[R[i].t]?.title && esc(D.subjects[R[i].t].title)].filter(Boolean).join(" · ");
  const duration = (i) => R[i].m ? `${R[i].m} min` : "";
  const linkTo = (i) => {
    const work = R[i];
    return `<a href="${work.href}"${work.kind === "inquiry" ? ` class="inquiry" aria-label="Read the inquiry, ${esc(work.p)}"` : ""}>${work.kind !== "reading" ? `<small>${kindOf(i)}</small>` : ""}${work.h}</a>`;
  };
  // ── Pages ──────────────────────────────────────────────────────────────
  const subjects = () =>
    [...D.subjects]
      .sort((a, b) => Ref.sort(a.title, b.title))
      .map((x) => ({ ...x, g: `subject-${x.id}` }))
      .filter((x) => goal(x.g));
  const tiles = () =>
    `<ul class="tiles">${subjects()
      .map((x) => {
        const o = goal(x.g),
          own = o.aims,
          d = own.filter(has).length,
          on = S.goals.includes(x.g),
          p = picked.includes(x.g);
        return `<li${p ? ' class="picked"' : ""}><a href="#${x.g}"><b>${on ? dot(x.g) : ""}${esc(x.title)}</b><span>${d ? `${d} of ${own.length} steps done` : n(own.length, "step")}</span></a>${on ? "" : `<button type="button" class="plus" data-pick="${x.g}" aria-pressed="${p}" aria-label="Choose ${esc(x.title)} together with others">${p ? "✓" : "+"}</button>`}<button type="button" class="btn" data-go="${x.g}">${on ? "Go on" : S.goals.length ? "Add" : "Start"}<span class="sr"> ${esc(x.title)} from the beginning</span></button></li>`;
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
    box.innerHTML = `<p><b>${list(picked.map(short))}</b>${S.goals.length ? " beside what you have" : ""}: ${n(p.order.length, "step")}, ${hours(p.order)}. ${picked.length + S.goals.length < 2 ? "Choose another to study beside it." : relate(p)}</p><span><button type="button" class="link" data-unpick>Clear</button> <button type="button" class="btn btn--go" data-together>${picked.length > 1 ? "Start together" : S.goals.length ? "Add it" : "Start"}</button></span>`;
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
            : `${(wood.where.size - D.readings.length).toLocaleString("en-GB")} entries, a leaf for each. The higher a chapter stands, the more it rests on.`);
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
      hover: (title, e) => title ? titles.show(title, new DOMRect(e.clientX, e.clientY, 0, 0)) : titles.hide(),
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
      goals: l.map((x) => ({ want: new Set([...x.want].filter((i) => D.readings[i])), ink: ink(x.id) })),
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
      more = `Beside what you have it adds ${n(a.fresh.length, "step")}, ${hours(a.fresh)}`;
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
        ? `<a class="link" href="${readHref(x.own)}">Open this ${R[x.own].kind}</a>`
        : e
          ? `<a class="link" href="/atom/${e[0]}">Open this entry</a>`
          : "";
    box.innerHTML = `<div class="way"><button type="button" class="link" data-wood="back">Back to the whole library</button><figcaption><small>${x.what}</small><b>${x.h}</b><span>${x.order.length ? `${n(l.length, "step")} ${x.order.length === l.length ? "from the very beginning" : "left"}, ${hours(l)}` : "No step leads here yet"}</span>${warning(x)}${j ? `<p>${j}</p>` : ""}</figcaption><a class="mini-a" href="#to-${g}" aria-label="See the journey">${tree(x, { small: true })}</a><p>${begin(g, l)}</p><p><a class="link" href="#to-${g}">See the stages</a> ${open} ${l.length && !S.goals.includes(g) && !picked.includes(g) ? `<button type="button" class="link" data-pick="${g}" data-wood="back">Choose others beside it</button>` : ""}</p></div>`;
    if (innerWidth < 860) box.scrollIntoView({ block: "nearest" });
  }
  function start(explore = false) {
    const returning = S.goals.length > 0 && !explore;
    if (returning) {
      if (S.goals.length > 1) journeys();
      else journey(cur().id);
    } else {
      main.innerHTML = `<section class="hero hero--wood"><div>
        <h1>What do you want to understand?</h1>
        <p class="lead">Name a theorem, an idea or a whole subject, or pick a leaf. Archē shows what it rests on and takes you there one step at a time.</p>
        <a class="ask" href="#reference" aria-label="Search the reference">${GLASS} Sylow, compactness, Fourier…</a>
        <p class="tries" id="tries"><span>For example</span> ${D.tries.map(([g, t]) => `<button type="button" data-show="${g}" aria-pressed="false">${t}</button>`).join("")}</p>
        <a class="wander" href="#more">Look around <span aria-hidden="true">↓</span></a>
      </div><figure id="demo"></figure></section>`;
      picture();
      $(".hero").onclick = exploreWood;
    }
    main.insertAdjacentHTML("beforeend", `<section id="subjects" tabindex="-1">
      <h2>${returning ? "Start another subject" : "Or start a subject from the beginning"}</h2>
      <p class="quiet">Several at once? Choose them with the plus. What they share you read once.</p>
      ${tiles()}
    </section>${more(returning)}`);
  }
  function exploreWood(e) {
    const b = e.target.closest("[data-show],[data-wood]");
    if (!b) return;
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
      $("canvas").focus({ preventScroll: true });
    }
    if (w === "to") mount.go(b.dataset.path ? b.dataset.path.split(",").map(Number) : []);
    if (w === "large") {
      const on = root.classList.toggle("wide");
      b.textContent = on ? "Smaller" : "Larger";
      b.setAttribute("aria-pressed", on);
    }
  }
  listen("keydown", (e) => {
    if (e.key === "Escape" && root.classList.contains("wide")) $('[data-wood="large"]').click();
  });
  // One invitation to read, whether this is one journey or a shared step.
  function invitation(i, { first, serves = "", needs, others }) {
    const leads = R.findIndex((r, k) => r.w[i] && r.n.includes(i) && needs(k));
    const subject = info(i);
    const why = R[i].about && R[i].about !== R[i].h ? `<p>${R[i].about}</p>` : leads === -1 ? "" : `<details${innerWidth >= 860 ? " open" : ""}>
      <summary>Where this leads</summary>
      <p><a href="${readHref(leads)}">${R[leads].h}</a></p><p>${R[leads].w[i]}</p>
    </details>`;
    return `<div class="next">
      <small>${first ? "First" : "Next"} · ${subject}${R[i].m ? ` · ${hours([i])}` : ""}</small>${serves}
      <h2><a href="${readHref(i)}">${R[i].h}</a></h2>
      <div class="actions"><a class="btn btn--go" href="${readHref(i)}">Read <span aria-hidden="true">→</span></a>
        <button type="button" class="link" data-know="${i}">${R[i].kind === "reading" ? "I know this" : "Mark complete"}</button>
      </div>
      ${why}${others.length ? `<details><summary>Other places to start</summary><ul>${others.join("")}</ul></details>` : ""}
    </div>`;
  }
  function card(o) {
    const i = next(o);
    if (i === undefined)
      return `<div class="next"><h2>${pending(o).length ? (o.order.length ? "You have finished the steps" : "Read the entry") : "You are there"}</h2>${last(o)}<p><a href="#subjects">Choose what comes now</a></p></div>`;
    return invitation(i, {
      first: left(o).length === o.order.length,
      needs: (k) => o.want.has(k) && !has(k),
      others: open(o).filter((k) => k !== i).slice(0, 3).map((k) => `<li><a href="${readHref(k)}">${R[k].h}</a></li>`),
    });
  }
  const warning = (o) =>
    (o.entry !== undefined && [...o.gap, o.entry].some((i) => D.entries[i][9])) || o.order.some((i) => R[i].missing)
      ? '<p class="missing">Some prerequisites are missing from the library.</p>'
      : "";
  // Readings are only part of the way when the destination is an entry that no reading covers.
  function last(o) {
    if (o.entry === undefined) return "";
    const steps = finalSteps(o);
    if (!steps.length) return `<p><a href="/atom/${D.entries[o.entry][0]}">Open the entry</a></p>`;
    const todo = pending(o);
    return `<p>${todo.length ? "After the readings, continue in the library." : "You have read the entries too."}</p>
      <details ${!left(o).length ? "open" : ""}><summary>${steps.length === 1 ? "One entry" : steps.length + " entries in order"}</summary>
      <ol>${steps
        .map(
          (k) => `<li><a href="/atom/${D.entries[k][0]}">${esc(D.entries[k][1])}</a>
        <button type="button" class="link" data-met="${k}">${S.met.has(k) ? "Mark unread" : "I’ve read this"}</button></li>`,
        )
        .join("")}</ol></details>`;
  }

  function stage(o, k) {
    const s = o.stages[k],
      nx = next(o);
    if (s.fruit && o.id === "all") return `<div class="about"><h2>${s.h}</h2><a href="#to-${s.for[0]}">See this journey</a></div>`;
    if (s.fruit && !s.read.length) return `<div class="about"><h2>${o.h}</h2><p>${o.what}</p>${last(o)}</div>`;
    const q = D.inquiries[s.q];
    const question = q?.q ?? R[s.read[0]].about;
    const topic = q && !s.read.some((i) => R[i].kind === "inquiry")
      ? `<a class="inquiry" href="/inquiry/${q.id}">Read the inquiry</a>` : "";
    const list = s.read.map((i) => `<li class="${has(i) ? "has" : i === nx ? "now" : ""}">${LEAF(has(i) ? "has" : i === nx ? "now" : "")}${linkTo(i)}<span>${duration(i)}</span></li>`);
    const all = s.read.every(has);
    return `<div class="about"><small>${info(s.read[0])}</small><h2>${name(s)}</h2>${question && question !== s.h ? `<p>${question}</p>` : ""}${topic}<ul class="reads">${list.join("")}</ul>
      <button type="button" class="link" data-stage="${s.read.join()}">${all ? "Mark stage incomplete" : "Mark stage complete"}</button></div>`;
  }
  /** The next reading of a plan with several goals, for whom it is, and what comes next for each of the others. */
  function turn(p) {
    const i = p.order[0];
    if (i === undefined)
      return `<div class="next"><h2>${p.lanes.some((l) => l.state !== "rest" && pending(l).length) ? "Continue with the entries below" : p.lanes.every((l) => l.state === "rest") ? "All of them rest" : p.lanes.some((l) => l.state === "rest") ? "What does not rest is done" : "You are there"}</h2><p><a href="#subjects">Choose what comes now</a></p></div>`;
    const on = p.serves(i);
    const seen = new Set([i]),
      other = p.run
        .filter((l) => !on.includes(l.id))
        .flatMap((l) => {
          const k = p.order.find((k) => l.want.has(k) && Way.before(R[k]).every((j) => has(j) || !l.want.has(j)));
          return k === undefined || seen.has(k) ? [] : (seen.add(k), [[l, k]]);
        });
    return invitation(i, {
      serves: `<p class="for">${on.map((g) => `<span>${dot(g)}${short(g)}</span>`).join("")}</p>`,
      needs: (k) => p.order.includes(k),
      others: other.map(([l, k]) => `<li>${dot(l.id)}<a href="${readHref(k)}">${R[k].h}</a></li>`),
    });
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
        `<li class="${m ? "" : "now"}">${lines}${on.length > 1 ? `<i class="tie" style="left:${Math.min(...xs) - 9}px;width:${Math.max(...xs) - Math.min(...xs) + 18}px"></i>` : ""}${on.map((l) => `<i class="knob" data-node-title="${nodeTitle(topics[r.q].h)}" style="left:${X(l)}px;border-color:${css(ink(l.id))}${m ? "" : `;background:${css(ink(l.id))}`}"></i>`).join("")}<details${m ? "" : " open"}><summary><b>${topics[r.q].h}</b><span class="sr">for ${list(r.for.map(short))}</span><span class="num">${n(r.read.length, "step")}</span></summary><ul class="reads">${r.read.map((i) => `<li>${LEAF(i === p.order[0] ? "now" : "")}${linkTo(i)}<span>${duration(i)}</span></li>`).join("")}</ul></details></li>`,
      );
      L.filter((l) => l.after > first && l.after <= k).forEach((l) =>
        out.push(
          `<li class="end">${L.filter((x) => x.after > k)
            .map((x) => strand(x, "0", "0"))
            .join(
              "",
            )}${strand(l, "0", "50%")}<i class="ripe" data-node-title="${nodeTitle(l.h)}" style="left:${X(l)}px;background:${css(ink(l.id))}"></i><p><b>${l.h}</b> <span>reached after ${n(l.after, "step")}, ${hours(p.order.slice(0, l.after))}</span></p></li>`,
        ),
      );
    });
    const few = 14,
      cut = !whole && out.length > few + 4;
    return `<ol class="strands" style="--wide:${wide + 14}px">${(cut ? out.slice(0, few) : out).join("")}</ol>${cut ? `<p><button type="button" class="btn" data-whole>Show all the way, ${n(rows.length - few, "more stage")}</button></p>` : ""}`;
  }
  function journeys() {
    if (shown !== "all") ((chosen = null), (shape = null), (shown = "all"));
    const p = plan(),
      how = shape === "strands" ? "strands" : "tree",
      total = new Set(p.lanes.filter((l) => l.state !== "rest").flatMap((l) => l.order)),
      d = [...total].filter(has).length;
    const says = {
      reached: (l) => (l.entry !== undefined && !D.entries[l.entry][4] ? last(l) : "You are there."),
      rest: (l) => `Resting. ${n(l.left.length, "step")} left.`,
      within: (l) => `On the way to ${short(l.host)}, reached with step ${l.after} of ${p.order.length}.`,
      open: (l) =>
        `${n(l.left.length, "step")} left, ${hours(l.left)}${p.run.length > 1 ? `. Reached with step ${l.after} of ${p.order.length}.` : "."}`,
    };
    const lanes = p.lanes
      .map((l, k) => {
        const done = l.order.length - l.left.length;
        return `<li class="${l.state}"><h3>${dot(l.id)}<a href="#to-${l.id}">${l.h}</a></h3><span class="meter"><i style="width:${(100 * done) / Math.max(1, l.order.length)}%;background:${css(ink(l.id))}"></i></span><p>${says[l.state](l)}</p><p>${l.state === "rest" ? `<button type="button" class="link" data-wake="${l.id}">Go on with it</button>` : l.state === "open" && p.lanes.length > 1 ? `<button type="button" class="link" data-rest="${l.id}">Let it rest</button>` : ""}${S.one && l.state === "open" && l !== p.run[0] ? `<button type="button" class="link" data-first="${l.id}">Put it first</button>` : ""}<button type="button" class="link" data-drop="${l.id}">${l.state === "reached" ? "Put it away" : "Leave it"}</button></p></li>`;
      })
      .join("");
    main.innerHTML = `<section class="journey several"><div class="cols"><aside><header><h1>Your journeys</h1><div class="bar" role="img" aria-label="${d} of ${total.size} steps done"><span><i style="width:${(100 * d) / Math.max(1, total.size)}%"></i></span>${total.size ? `${d} of ${total.size} done` : "Nothing is under way"}${p.order.length ? `, ${hours(p.order)} left` : ""}</div></header>${turn(p)}</aside><div class="view">${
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
                  ["tree", "Tree"],
                  ["strands", "Strands"],
                ]
                  .map(([k, t]) => `<button type="button" data-shape="${k}" aria-pressed="${k === how}">${t}</button>`)
                  .join("")}</span>`
              : ""
          }</div>`
        : ""
    }<div class="pane" id="pane"></div><ul class="lanes">${lanes}</ul><p class="relate">${relate(p)}</p><p><a class="btn" href="#subjects">Add a subject</a> <a class="wander" href="#more">Look around</a></p></div></div></section>`;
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
    const how = shape === "list" ? "list" : "tree";
    if (chosen !== null && !o.stages[chosen]) chosen = null;
    const at = chosen ?? o.stages.findIndex((s) => s.read.includes(nx));
    const side = draft
      ? `<div class="next"><h2>${o.order.length ? `${n(l.length, "step")}, ${hours(l)}` : "No step leads here yet"}</h2><p>${d ? `You have ${d} of the ${o.order.length} already.` : `This is one suggested order.`} ${l.length ? "Choose any stage to open its texts." : ""}</p>${l.length || o.entry !== undefined ? `<p>${begin(g, l)}</p>${joins(g) ? `<p>${joins(g)}</p>` : ""}` : ""}${last(o)}</div>`
      : card(o);
    main.innerHTML = `<section class="journey${draft ? " preview" : ""}"><div class="cols"><aside><header><div><small>${draft ? "I want to get here" : "Your journey"}</small><h1>${o.h}</h1></div><div class="bar" role="img" aria-label="${d} of ${o.order.length} steps done"><span><i style="width:${(100 * d) / Math.max(1, o.order.length)}%"></i></span>${d} of ${o.order.length} steps${l.length ? ` · ${hours(l)} left` : ""}</div></header>${side}${warning(o)}${at >= 0 && (chosen !== null || draft) && !narrow && how !== "tree" ? stage(o, at) : ""}${!draft ? `<div class="others"><a href="#subjects">Add a subject</a><a href="#more">Look around</a><details><summary>Manage</summary><button type="button" class="link" data-drop="${g}">Leave this journey</button></details></div>` : ""}</aside><div class="view">${
      `<div class="shape" role="group" aria-label="Show as"><span class="hint">${how === "tree" ? "Choose a stage to see its texts" : "From the beginning"}</span>${[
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
    if (o.stages[at]) {
      const panel = stage(o, at);
      if (innerWidth < 860) pane.insertAdjacentHTML("beforebegin", panel);
      else {
        const card = $("aside .next");
        card.insertAdjacentHTML("afterend", panel);
        if (chosen !== null && !$(".preview")) card.hidden = true;
      }
      if (chosen !== null) {
        const about = $(".about");
        about.tabIndex = -1;
        about.insertAdjacentHTML("afterbegin", `<button type="button" class="link close-stage" data-close-stage>Close stage</button>`);
      }
    }
    centreTree(pane);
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
    return `<ol class="rails" style="--rail:${wide * LW + 14}px">${o.stages.map((s, k) => `<li class="${state(s, nx)} ${s.fruit ? "goal" : ""}"><svg viewBox="0 0 ${wide * LW + 14} 100" preserveAspectRatio="none" aria-hidden="true">${row(k)}</svg><span class="knot" data-node-title="${nodeTitle(name(s))}" style="left:${X(k)}px"></span><button type="button" data-node-title="${nodeTitle(name(s))}" data-k="${k}" aria-expanded="${k === k0}"><b>${name(s)}</b><span>${s.read.length ? leaves(s.read, nx) : ""}</span></button>${k === k0 ? stage(o, k) : ""}</li>`).join("")}</ol>`;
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
      beside = R.filter((r, i) => r.t === t && r.kind === "reading" && !o.want.has(i)).length,
      d = own.filter(has).length,
      on = S.goals.includes(g),
      i = next(o);
    const qs = [...new Set(o.stages.flatMap((s) => (s.q !== null && (topics[s.q].t === t || own.includes(s.read[0])) ? [s.q] : [])))];
    main.innerHTML = `<section class="hero hero--subject"><div><h1>${esc(T.title)}</h1><p class="lead">${n(own.length, "step")} in ${n(qs.length, "chapter")}, ${hours(own)}.${o.order.length > own.length ? ` ${o.order.length - own.length} more ${o.order.length - own.length === 1 ? "comes on the way." : "come on the way, mostly from other subjects."}` : ""}${beside ? ` ${beside} can wait.` : ""}</p>${i !== undefined ? `<p><button type="button" class="btn btn--go" data-go="${g}">${on ? "Go on" : "Start from the beginning"}</button></p><p class="quiet">${on || d ? "Next" : "First"} · <a href="${readHref(i)}">${R[i].h}</a></p>` : "<p>You have all of it.</p>"}${T.written ? `<p><a href="/subject/${T.id}">Read the introduction to ${esc(T.title)}</a></p>` : ""}</div><figure><a href="#to-${g}">${tree(o, { small: true })}<span class="get">See it as a tree</span></a></figure></section>
      <section><h2>The chapters, in an order you can follow</h2><ol class="chapters">${qs
        .map((q) => {
          const l = R.flatMap((r, i) => (r.q === q ? [i] : [])).sort(
            (a, b) => (o.order.indexOf(a) + 1 || 999) - (o.order.indexOf(b) + 1 || 999),
          );
          const chapter = topics[q];
          const g = chapter.id ? "question-" + chapter.id : "page-" + l[0];
          return `<li><details${l.includes(i) ? " open" : ""}><summary><b>${chapter.h}</b><span class="q">${chapter.q}</span>${leaves(l, i)}</summary>
            <ul class="reads">${l.map((j) => `<li class="${has(j) ? "has" : ""}">${LEAF(has(j) ? "has" : j === i ? "now" : "")}${linkTo(j)}<span>${o.want.has(j) ? "" : "can wait, "}${duration(j)}</span></li>`).join("")}</ul></details><a class="get" href="#to-${g}">See its path</a></li>`;
        })
        .join("")}</ol></section>
      <section><a class="ask" href="#themes-${id}">${GLASS} Look something up in ${esc(T.title)}</a></section>`;
  }
  const theme = (f) => `#theme-${D.families[f][2]}`;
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
      <div class="sheet">${warning(o)}<p><a class="btn" href="/atom/${e[0]}">Open the entry</a></p></div>
      <p>${o ? `<a class="btn btn--go" href="#to-${g}">Get here</a> <span class="then">${left(o).length ? `${n(left(o).length, "step")}, ${hours(left(o))}` : o.order.length ? "You have finished the steps" : "No step leads here yet"}</span>` : "No step leads here yet."}</p>${told ? `<p>Told in <a href="${readHref(e[5][0])}">${told.h}</a></p>` : ""}<p><a href="#land-${i}">See where it stands in the library</a></p>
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
    if (D.entries[i] && D.families[D.entries[i][7]][1] < 0) return location.replace("/atom/" + D.entries[i][0]);
    start(true);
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

  // Bookmarks made before readings opened in the library still go to the text.
  function read(i) {
    if (!R[i]) return lost();
    location.replace(readHref(i));
  }
  function more(returning) {
    const pictures = [
      ["The page of the day", "/day", "A picture to play with and a story, new each day."],
      ["The map", "/map", "All of mathematics in the plan as one plant from above."],
      ...viewNames.map((id) => [VIEWS[id].title, `/views/${id}`, VIEWS[id].about]),
      ["The library by name", "/library", "All the subjects, with their families of definitions, theorems and problems."],
      ["The whole plan", "/plan", "Every subject with its questions, including the readings still to come."],
      ["Techniques", "/techniques", "What to try when you recognise a familiar problem."],
      ["Search the library", "/find", "Look up a name, a formula or a question."],
    ];
    return `<section id="more" tabindex="-1"><h2>Look around</h2>
      <section aria-labelledby="pictures"><h3 id="pictures">Pictures and stories</h3>
        <ul class="ideas">${pictures.map(([title, href, about]) => `<li><a href="${href}"><b>${esc(title)}</b><span>${esc(about)}</span></a></li>`).join("")}</ul>
      </section>
      ${returning ? '<p><a href="#explore">Explore the landscape</a></p>' : ""}
      <details><summary>Ideas that run through several subjects</summary><ul class="ideas">${D.ideas.map((x) => `<li><a href="#to-idea-${x.id}"><b>${x.h}</b><span>${x.q}</span></a></li>`).join("")}</ul></details>
      <p><a href="/next">What next?</a> · <a href="/desk">Your desk</a></p></section>`;
  }
  const lost = () => {
    main.innerHTML = '<section><h1>There is nothing here</h1><p><a href="#start">Back to the start</a></p></section>';
  };

  function go() {
    titles.hide();
    if (dailyStory()) return;
    let h = (referenceRoute(location.hash) ? from : location.hash.slice(1)) || "start";
    // Links from the library survive changes to the order of the catalogue.
    if (h.startsWith("atom-")) h = "to-entry-" + D.entries.findIndex((e) => e[0] === h.slice(5));
    if (h.startsWith("text-")) h = "to-reading-" + R.findIndex((r) => r.d === h.slice(5));
    const [a, ...b] = h.split("-"),
      id = b.join("-");
    const routes = {
      start,
      subjects: start,
      more: start,
      journey: start,
      explore: () => start(true),
      entry: () => entry(+id),
      land: () => land(+id),
      subject: () => subject(id),
      question: () => question(id),
      read: () => read(+id),
      to: () => journey(id, true),
    };
    close();
    if (!/^[a-zA-Z0-9._-]+$/.test(h) || !Object.hasOwn(routes, a)) return lost();
    tray();
    routes[a]();
    if (h !== from) {
      const jump = a === "subjects" || a === "more" ? $("#" + a) : null;
      if (jump) {
        jump.scrollIntoView();
        jump.focus({ preventScroll: true });
      } else {
        scrollTo(0, 0);
        if (from !== null) main.focus({ preventScroll: true });
      }
    }
    from = h;
  }
  /** Draws the same page again where it stands. */
  const again = () => {
    const y = scrollY;
    go();
    scrollTo(0, y);
  };
  listen("hashchange", () => {
    if (!referenceRoute(location.hash) && (location.hash.slice(1) || "start") !== from) go();
  });
  listen("arche-journey-changed", () => {
    restore();
    again();
  });
  // A page restored from the browser's back/forward cache may predate a
  // completion on the very text we just came back from.
  listen("pageshow", (e) => {
    if (e.persisted) {
      restore();
      again();
    }
  });
  let was = innerWidth;
  listen("resize", () => {
    if (Math.abs(innerWidth - was) > 30) {
      was = innerWidth;
      again();
    }
  });
  root.addEventListener("click", (e) => {
    const jump = e.target.closest('a[href^="#"]');
    if (jump && referenceRoute(jump.hash)) jump.focus({ preventScroll: true });
    if (jump && jump.hash === location.hash) {
      if (jump.hash === "#subjects" || jump.hash === "#more") $(jump.hash)?.scrollIntoView();
      else if (jump.hash === "#start" || jump.hash === "#journey") scrollTo(0, 0);
    }
    const b = e.target.closest("button");
    if (!b) return;
    const d = b.dataset;
    if (d.closeStage !== undefined) {
      const was = chosen;
      chosen = null;
      again();
      $(`button[data-k="${was}"]`)?.focus();
    }
    if (d.k !== undefined) {
      chosen = chosen === +d.k ? null : +d.k;
      again();
      const focus = chosen !== null && $(".tree-pane") && e.detail === 0 ? $(".about") : $(`button[data-k="${d.k}"]`);
      focus?.focus({ preventScroll: true });
      if (innerWidth < 860 && $(".tree-pane")) $(".view .shape")?.scrollIntoView({ block: "start" });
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
    if (d.know !== undefined) {
      mark([+d.know], "known");
      again();
    }
    if (d.stage) {
      const steps = d.stage.split(",").map(Number);
      mark(steps, steps.every(has) ? false : "known");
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
  });

  (async () => {
    try {
      [D, placement] = await library((size) => {
        const g = $("#got");
        if (g) g.textContent = size;
      });
      if (signal.aborted) return;
      const journey = makeJourney(D, placement);
      ({ S, R, topics, has, keep, restore, goal, planOf, plan, finalSteps, pending } = journey);
      ({ left, next, css, ink, dot, LEAF, leaves, state, tree, name, united } = treeTools(journey));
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
