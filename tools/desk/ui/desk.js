// The desk itself: today's assignments, the texts to review, the whole project, and what may go online.
import { fits, fold, get, h, many, n, rich, upper, web } from "./parts.js";
import { forget, verify } from "./verify.js";

const $ = (id) => document.getElementById(id);
let S = null; // the state, as desk.mjs gives it

function say(words, act) {
  $("said").replaceChildren(words, ...(act ? [act] : []));
  $("said").dataset.on = "";
  clearTimeout(say.t);
  say.t = setTimeout(() => delete $("said").dataset.on, act ? 9000 : 3200);
}
async function send(deed, what = {}) {
  const res = await fetch(`/_desk/api/${deed}`, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify(what) }).catch(() => null);
  if (res?.ok) return res.json();
  say(res ? (await res.json()).says : "The desk is closed. Start it again.");
  return null;
}
/** A button that asks once more before it acts. */
function twice(label, sure, act, kind = "button") {
  const b = h(`button.${kind}`, { onclick() {
    if (b.dataset.sure) return act();
    b.dataset.sure = "1";
    b.textContent = sure;
    b.classList.add("button--sure");
    setTimeout(() => { delete b.dataset.sure; b.textContent = label; b.classList.remove("button--sure"); }, 4000);
  } }, label);
  return b;
}

const STANDS = {
  ready: ["To read", (t) => t.ready && t.asked && t.standing === "open", "Certified, settled by Astra, and read once for the house style. Each says why it comes to you, and where to look."],
  passing: ["Passing without you", (t) => t.ready && !t.asked && t.standing === "open", "Finished, and you are not asked to read them: small corrections, exercises, and texts whose batch you judge by the few that were drawn. Read any of them if you like. A comment stops a text, and its whole batch. One that does not pass with a batch goes online only once you approve it. Below them stands what a release brings besides texts."],
  waiting: ["Not finished", (t) => !t.ready && !t.draft && !t.rests && t.standing === "open", "Written, but a certificate, Astra's review or the reading for the house style is missing. You may read ahead; none goes online before that."],
  trust: ["Taken on trust", (t) => t.trust && t.standing === "open", "These take something on trust. Each such thing is proved first, in units of its own, and then the text comes to you. Your comments and approvals are kept. You can read any of them, but nothing is asked of you."],
  rework: ["Being reworked", (t) => t.rests && !t.trust && t.standing === "open", "Claude is changing these: readings without the new design, inquiries in the old form, and pages that your comments are changing. Nothing is asked of you here. Each comes back to you when it is ready."],
  writing: ["In progress", (t) => t.draft && !t.rests && t.standing === "open", "Threads are still writing these. You can read and comment, and approve them when they are finished."],
  back: ["Sent back", (t) => t.standing === "back", "Your comments are with Claude. A text comes back to you when each has an answer."],
  approved: ["Approved", (t) => t.standing === "approved", "If a text changes after your approval, it comes back to be read again."],
  rejected: ["Rejected", (t) => t.standing === "rejected", "These do not go online."],
};
const KIND = { reading: "Reading", inquiry: "Inquiry", design: "Plan of an inquiry", page: "Full page", treatise: "Treatise", subject: "Subject", arc: "Arc", atlas: "Atlas", story: "Story", guide: "Guide" };
const those = (stand) => S.texts.filter((t) => !t.beyond && STANDS[stand][1](t));


// ---- today ----

const drafts = {}; // what is typed for an assignment and not saved yet
let opened; // the assignment that is unfolded

/** Texts that are being reworked are not asked for, so an assignment of nothing else rests, as does one that names one in `after`. */
const resting = (id) => id in (S.rests ?? {});
const rests = (t) => (t.after ?? []).some(resting) || (t.texts?.length > 0 && t.texts.every(resting));
const minutesOf = (t) => (t.minutes && t.texts?.some(resting) ? Math.max(5, Math.round((t.minutes * t.texts.filter((id) => !resting(id)).length) / t.texts.length)) : t.minutes);

function today() {
  const tasks = Object.entries(S.tasks).map(([id, t]) => ({ id, ...t, answer: S.answers[id] ?? {} })).sort((a, b) => a.order - b.order);
  const later = tasks.filter((t) => !t.answer.done && rests(t));
  const left = tasks.filter((t) => !t.answer.done && !rests(t)), done = tasks.filter((t) => t.answer.done);
  if (opened === undefined && left.length) opened = left[0].id;
  const read = those("ready"), first = read[0];
  const minutes = left.reduce((sum, t) => sum + (minutesOf(t) ?? 0), 0);
  return [
    h("h1", {}, new Date().toLocaleDateString("en-GB", { weekday: "long", day: "numeric", month: "long" })),
    h("p.lead", {}, left.length ? `${many(left.length, "assignment")}, the most useful first. All of them together take about ${minutes < 90 ? `${minutes} minutes` : `${Math.round(minutes / 60)} hours`}.` : later.length ? "Nothing is asked of you now." : Object.keys(S.tasks).length ? "Everything Claude asked of you is done." : "No assignments yet. When Claude gives you a file with some, drop it anywhere on this page."),
    h("div.today", {},
      h("div", {}, !left.length && standsAt(read.length), h("ul", {}, left.map(task)), later.length > 0 && h("p.small", { style: "margin-top:24px" }, `${many(later.length, "more assignment")} ${later.length === 1 ? "waits" : "wait"} until the texts have been reworked: ${later.map((t) => t.title).join("; ")}.`), done.length > 0 && h("details", { style: "margin-top:32px" }, h("summary.quiet", {}, `${many(done.length, "assignment")} done`), h("ul", { style: "margin-top:12px" }, done.map(task)))),
      h("aside.aside", {},
        first && h("section.next", {}, tree(), h("p", {}, `${many(read.length, "text")} to read. Next:`), h("h2", {}, rich(first.title)), h("a.button", { href: first.path }, "Begin")),
        left.length > 0 && standsAt(read.length),
        S.board.dates?.length > 0 && facts("Coming up", S.board.dates.map((d) => [d.day, d.what])))),
  ];
}
/** The whole desk in a few lines, each a way in. */
function standsAt(read) {
  const r = S.register, unfinished = those("waiting").length;
  const rows = [
    read > 0 && ["#review", "To read and approve", n(read)],
    unfinished > 0 && ["#review", "Written, not finished", n(unfinished)],
    r?.known > 0 && ["#verify", "Online with a known fault", n(r.known)],
    r && ["#verify", "Online, still to verify", `${n(r.left)} of ${n(r.texts)}`],
  ].filter(Boolean);
  return rows.length > 0 && h("section.stands", {}, h("h3", {}, "Where things stand"), h("ul", {}, rows.map(([href, name, much]) => h("li", {}, h("a", { href }, h("span", {}, name), h("b", {}, much))))));
}
const facts = (title, rows) => h("section", {}, h("h3", {}, title), h("dl", {}, rows.map(([a, b]) => h("div", {}, h("dt", {}, a), h("dd", {}, b)))));

function task(t) {
  const open = opened === t.id, draft = drafts[t.id] ??= { words: t.answer.words ?? "", choice: t.answer.choice ?? null };
  const verb = { read: "Read", decide: "Decide", check: "Check", do: "Do" }[t.kind] ?? "Do";
  const keep = (done) => send("answer", { id: t.id, words: draft.words.trim(), choice: draft.choice, done });
  const texts = (t.texts ?? []).filter((id) => !resting(id)).map((id) => S.texts.find((x) => x.id === id)).filter(Boolean);
  const texted = texts.filter((x) => x.standing !== "open").length;
  return h("li.task", { "data-open": open }, 
    h("button", { "aria-expanded": String(open), onclick() { opened = open ? null : t.id; draw(); } }, h("span", {}, t.title), h("span.small", {}, [t.answer.done ? "Done" : verb, t.due ? `by ${t.due}` : minutesOf(t) && `${minutesOf(t)} min`].filter(Boolean).join(" · "))),
    open && h("div.task__in", {},
      h("p", {}, rich(t.why)),
      t.steps && h("ol.steps", {}, t.steps.map((s) => h("li", {}, rich(s)))),
      texts.length > 0 && h("div.reads", {}, h("p.small", {}, `${texted} of ${texts.length} read`), texts.map((x) => h("a", { href: x.path }, h("span", {}, rich(x.title)), h("span.small", {}, stand(x))))),
      t.links?.length > 0 && h("p.links", {}, t.links.map((l) => h("a", { href: web(l.url), target: l.url.startsWith("/") ? "" : "_blank", rel: "noopener" }, l.name))),
      t.options && h("fieldset.ways", { "aria-label": "Your choice" }, t.options.map((o) => h("label", {}, h("input", { type: "radio", name: t.id, checked: draft.choice === o.label, onchange() { draft.choice = o.label; } }), h("span", {}, o.label), o.says && h("small", {}, o.says)))),
      h("textarea", { placeholder: t.ask ?? "Anything to add", "aria-label": t.ask ?? "Anything to add", value: draft.words, oninput(e) { draft.words = e.target.value; } }),
      h("div.row", {},
        h("button.button.button--main", { async onclick() { if (await keep(true)) { opened = undefined; delete drafts[t.id]; say(`Done: ${t.title}`); } } }, t.answer.done ? "Save" : "Done"),
        t.answer.done ? h("button.plain", { onclick: () => keep(false) }, "Open it again") : h("button.plain", { async onclick() { if (await keep(false)) say("Kept for later."); } }, "Keep for later"))));
}

function stand(t) {
  const open = t.comments.filter((c) => c.open).length, settled = t.comments.length - open;
  if (t.standing === "approved") return t.trust ? "Approved, waits for proofs" : t.rests ? "Approved, now being reworked" : t.beyond || t.ready || t.passes ? "Approved" : "Approved, not finished";
  if (t.standing === "back") return `Sent back with ${many(open, "comment")}`;
  if (t.standing === "rejected") return "Rejected";
  if (t.beyond) return open ? `${many(open, "comment")}, not sent back yet` : settled ? "Changed after your comments" : "";
  if (open) return `${many(open, "comment")}, not sent back yet`;
  if (settled) return "Changed after your comments";
  if (t.trust) return `${many(t.trust.length, "place")} on trust`;
  if (t.rests) return "Being reworked";
  if (t.draft) return "Still being written";
  return t.ready ? "" : { unread: "Not read by Astra", reading: "Astra is reading it", talk: "Astra and Claude discuss it", changed: "Changed since Astra read it" }[t.review] ?? (t.lean?.open || t.lean?.bare?.length ? `${many(t.lean.open + t.lean.bare.length, "certificate")} missing` : "Not read for the house style");
}


// ---- review ----

let picked = "ready", wanted = "", most = 80; // which texts, the words that were typed, and how many are drawn
const chosen = new Set(); // the texts that are ticked, by name
let asking = false; // whether the bar asks what to do with the unfinished ones among them

const free = (t) => t.standing === "open" && !t.draft && !t.rests && !t.comments.some((c) => c.open);

/** Two small signs: what Lean has certified, and where Astra's review stands. The words are in the tip. */
const signs = (t) => h("span.signs", {}, [["Lean", t.checks.lean.state, t.checks.lean.says.join(" ")], ["Astra", t.checks.astra.state, t.checks.astra.says]].map(([name, state, says]) => h(`span.sign.sign--${state}`, { title: says, "aria-label": `${name}: ${says}` }, name)));

const tick = (some, words) => {
  const all = some.every((t) => chosen.has(t.id));
  return h("input.tick", { type: "checkbox", checked: all, indeterminate: !all && some.some((t) => chosen.has(t.id)), "aria-label": words, onchange() { for (const t of some) all ? chosen.delete(t.id) : chosen.add(t.id); asking = false; draw(); } });
};

function review() {
  const whole = those(picked), found = fits(wanted), some = wanted ? whole.filter((t) => found(fold(`${t.title} ${t.id} ${t.subject} ${t.group ?? ""}`))) : whole;
  const groups = Map.groupBy(some.slice(0, most), (t) => t.subject), of = Map.groupBy(some, (t) => t.subject);
  for (const id of chosen) if (!some.some((t) => t.id === id)) chosen.delete(id);
  return [
    h("h1", {}, "Review"),
    h("p.lead", {}, STANDS[picked][2]),
    S.job.limited && h("p.small", { style: "margin-top:14px" }, "GitHub's hourly limit is reached. The texts here are new all the same; what Astra said, and which work is finished, may be up to an hour old."),
    S.job.out?.length > 0 && h("p.small", { style: "margin-top:14px" }, `Left out for now, because the site does not build with it: ${S.job.out.map((p) => p.title).join("; ")}.`),
    S.job.less?.length > 0 && h("details.less", {}, h("summary.plain", {}, `${many(S.job.less.length, "pull request")} ${S.job.less.length === 1 ? "looks" : "look"} a little different here`),
      h("p.small", {}, "Each changes code that the whole site shares, and the working branch may have changed the same lines since. Here the working branch counts, so a page may lack something that its pull request adds."),
      h("ul.small", {}, S.job.less.map((p) => h("li", {}, `${p.title} (${p.n}): ${p.files.map((f) => f.replace(/^web\//, "")).join(", ")}`)))),
    h("div.pick", { role: "group", "aria-label": "Which texts" }, Object.entries(STANDS).map(([key, [name]]) => h("button", { "aria-pressed": String(key === picked), onclick() { picked = key; most = 80; wanted = ""; chosen.clear(); asking = false; draw(); } }, name, h("i", {}, n(those(key).length + (key === "passing" ? groupsLeft().length : 0)))))),
    whole.length > 12 && h("div.tools", {}, h("input.seek", { type: "search", placeholder: "Find a title or a name", "aria-label": "Find a text in this list", value: wanted, oninput(e) { wanted = e.target.value; most = 80; draw(); } })),
    some.length > 1 && h("label.all", {}, tick(some, "Choose all"), `Choose all ${n(some.length)}`),
    some.length ? [...groups].map(([subject, texts]) => (texts[0].changed !== undefined ? fixes(texts, some) : h("section.group", {},
      h("header", {}, h("h2", {}, subject), h("label.all", {}, tick(of.get(subject), `Choose all in ${subject}`), many(of.get(subject).length, "text")), picked === "ready" && h("a.button", { href: texts[0].path }, "Begin here")),
      h("div", {}, [...Map.groupBy(texts, (t) => t.group)].map(([group, own]) => [group && group !== subject && h("p.under", {}, group), own.map((t) => h("div.text", {}, tick([t], `Choose ${t.title}`), h("a.text__title", { href: t.path }, rich(t.title)), h("span.small", { title: t.rests ?? (t.again ? "You judged it or commented on it before." : t.why) }, stand(t) || KIND[t.kind]), signs(t)))])))))
      : h("p.nothing", {}, wanted ? "No text fits." : { ready: "Nothing waits for you.", passing: "Nothing passes without you now.", waiting: "Everything is finished.", trust: "Nothing is taken on trust.", rework: "Nothing is being reworked.", writing: "No thread has unfinished texts here.", back: "Nothing is sent back.", approved: "Nothing is approved yet.", rejected: "Nothing is rejected." }[picked]),
    some.length > most && h("button.button", { style: "margin-top:24px", onclick() { most += 160; draw(); } }, `Show more of the ${n(some.length - most)} left`),
    picked === "passing" && besides(),
    chosen.size > 0 && together(some.filter((t) => chosen.has(t.id))),
  ];
}

/** What can be done with all chosen texts at once. */
function together(some) {
  const can = some.filter(free), done = some.filter((t) => t.standing !== "open"), unfinished = can.filter((t) => t.checks.lacks.length), rest = some.length - can.length - done.length;
  const undo = async (texts) => { if (await send("undo", { ids: texts.map((t) => t.id) })) { chosen.clear(); say(`${many(texts.length, "decision")} taken back.`); } };
  const approve = async (texts) => {
    if (!(await send("verdict", { texts: texts.map(({ id, mark }) => ({ id, mark })), verdict: "approve", sure: true }))) return;
    chosen.clear();
    asking = false;
    draw();
    say(`${many(texts.length, "text")} approved.`, h("button", { onclick: () => undo(texts) }, "Undo"));
  };
  const finished = can.filter((t) => !unfinished.includes(t));
  return h("div.together", { role: "region", "aria-label": "The chosen texts" }, asking && unfinished.length ? [
    h("p", {}, h("b", {}, `${n(unfinished.length)} of these ${unfinished.length === 1 ? "is" : "are"} not finished.`), " Lean certificates are missing, or Astra's review is not settled."),
    finished.length > 0 && h("button.button", { onclick: () => approve(finished) }, `Approve the ${n(finished.length)} finished`),
    h("button.button.button--sure", { onclick: () => approve(can) }, finished.length ? `Approve all ${n(can.length)}` : `Approve ${can.length === 1 ? "it" : `all ${n(can.length)}`} anyway`),
    h("button.plain", { onclick() { asking = false; draw(); } }, "Back"),
  ] : [
    h("p", {}, `${n(some.length)} chosen`, rest > 0 && h("span", {}, `, ${n(rest)} cannot be approved now`)),
    can.length > 0 && h("button.button.button--light", { onclick() { if (!unfinished.length) return approve(can); asking = true; draw(); } }, `Approve ${n(can.length)}`),
    done.length > 0 && h("button.button.button--light", { onclick: () => undo(done) }, `Undo ${n(done.length)}`),
    h("button.plain", { onclick() { chosen.clear(); draw(); } }, "Clear"),
  ]);
}

const paragraph = (p) => h("p.change", {}, p.map(([how, words]) => (how === "=" ? h("span", {}, rich(words)) : h(how === "+" ? "ins" : "del", {}, rich(words)))));

const changes = new Map(); // what changed in a text, by its version, once it was asked for
let asks = [];
/** The changes of one text. They are heavy, so they are fetched when the text comes near the screen, some at a time. */
function changed(t) {
  const key = `${t.id} ${t.mark}`, box = h("div.fix__what");
  const show = () => {
    const all = changes.get(key);
    box.replaceChildren(...(all.length ? all.slice(0, 6).map(paragraph) : [h("p.small", {}, "Only links or marks changed, no words.")]),
      ...(all.length > 6 ? [h("details", { ontoggle(e) { if (e.target.children.length === 1) e.target.append(...all.slice(6).map(paragraph)); } }, h("summary.plain", { style: "margin-top:10px" }, many(all.length - 6, "more change")))] : []));
  };
  if (changes.has(key)) { show(); return box; }
  box.style.minHeight = `${Math.min(t.changed, 6) * 60 + 20}px`;
  box.near = async () => {
    if (!asks.length) setTimeout(async () => {
      const some = asks.splice(0), got = await get(`changes?of=${encodeURIComponent(some.map((x) => x.t.id).join(","))}`);
      if (!got) for (const x of some) x.box.replaceChildren(h("p.small", {}, "The changes could not be fetched. ", h("button.plain", { onclick: () => { x.box.replaceChildren(); x.box.near(); } }, "Try again")));
      for (const x of got ? some : []) { changes.set(x.key, got[x.t.id]); x.box.style.minHeight = ""; x.show(); }
    }, 30);
    asks.push({ t, key, box, show });
  };
  near.observe(box);
  return box;
}
const near = new IntersectionObserver((seen) => { for (const e of seen) if (e.isIntersecting) { near.unobserve(e.target); e.target.near(); } }, { rootMargin: "600px" });

/** Corrections to what is online already. They are short, so they can be judged here, one by one or many at once. `all` are also those that are not drawn yet. */
function fixes(texts, all) {
  const whole = Map.groupBy(all.filter((t) => t.changed !== undefined), (t) => t.group), title = new Map(S.pulls.map((p) => [p.n, p]));
  return [...Map.groupBy(texts, (t) => t.group)].map(([subject, own]) => h("section.group", {},
    h("header", {}, h("h2", {}, subject), h("label.all", {}, tick(whole.get(subject), `Choose all in ${subject}`), `${many(whole.get(subject).length, "correction")} to what is online`)),
    h("div", {}, own.map((t) => h("article.fix", {},
      h("div.fix__head", {}, tick([t], `Choose ${t.title}`), h("a.text__title", { href: t.path }, rich(t.title)), signs(t)),
      changed(t),
      h("div.fix__acts", {},
        free(t) && h("button.button", { onclick() { chosen.clear(); chosen.add(t.id); asking = true; t.checks.lacks.length ? draw() : one(t); } }, "Approve"),
        t.standing !== "open" && h("button.button", { onclick: () => send("undo", { ids: [t.id] }) }, "Undo"),
        h("a", { href: t.path }, "Read or comment on the page"), h("span.small", {}, stand(t)),
        t.pull && h("span.small", {}, "from ", h("a", { href: web(title.get(t.pull)?.url ?? ""), target: "_blank", rel: "noopener" }, title.get(t.pull)?.title ?? `pull request ${t.pull}`))))))));
}
const one = async (t) => { chosen.clear(); asking = false; if (await send("verdict", { texts: [{ id: t.id, mark: t.mark }], verdict: "approve" })) say("Approved.", h("button", { onclick: () => send("undo", { ids: [t.id] }) }, "Undo")); };


// ---- beyond mathematics ----

/** Fields that the editor judges alone: neither Astra nor the reading for the house style stands before them. */
function beyond() {
  const by = new Map(S.texts.map((t) => [t.id, t])), fields = S.beyond ?? [];
  const row = (t) => h("div.sheet-row", {}, h("div", {}, h("a.text__title", { href: t.path }, rich(t.title)), t.says && h("p.small", {}, t.says)),
    h("span.small", {}, stand(t) || (t.kind === "beyond" ? "" : KIND[t.kind])), t.kind !== "beyond" && signs(t));
  return [
    h("h1", {}, "Beyond mathematics"),
    h("p.lead", {}, "First samples from four other fields. Astra does not check them: you are their reviewer. Comment on any part, send back, or approve. An approval is your judgement for Claude; nothing here goes online or is merged by it. The sign for Lean speaks only of the mathematics inside a text."),
    h("div", { style: "margin-top:44px" }, fields.length ? fields.map((f) => {
      const all = f.parts.flatMap((p) => p.texts).map((id) => by.get(id)).filter(Boolean), left = all.filter((t) => t.standing === "open");
      return h("section.group", {},
        h("header", {}, h("h2", {}, f.field), h("p.small", {}, f.says), h("p.small", {}, left.length ? `${n(left.length)} of ${n(all.length)} to judge` : "All judged"), left.length > 0 && h("a.button", { href: left[0].path }, left.length < all.length ? "Go on" : "Begin here")),
        h("div", {}, f.parts.map((p) => { const own = p.texts.map((id) => by.get(id)).filter(Boolean); return own.length > 0 && [h("p.under", {}, p.name), own.map(row)]; })));
    }) : h("p.nothing", {}, "Nothing is written beyond mathematics yet, or it has not been fetched.")),
  ];
}


// ---- project ----

const STATES = [["online", "Online"], ["ready", "Waits for you"], ["passing", "Passes without you"], ["waiting", "Not finished"], ["rework", "Being reworked"], ["planned", "Planned"]];
const LEAF = "M0 -1C.75 -.55 .75 .45 0 1C-.75 .45 -.75 -.55 0 -1Z";
let subject = "";
const svg = (tag, props, ...children) => {
  const el = document.createElementNS("http://www.w3.org/2000/svg", tag);
  for (const [k, v] of Object.entries(props)) el.setAttribute(k, v);
  el.append(...children);
  return el;
};
const tree = () => svg("svg", { viewBox: "-3 -4.4 7 7", "aria-hidden": "true" }, svg("path", { d: "M-0.5 2.2L-0.5 1A0.5 0.5 0 0 0 -1 0.5A1.5 1.5 0 0 1 -2.5 -1A3 3 0 0 1 3.5 -1A2.5 2.5 0 0 1 1 1.5A0.5 0.5 0 0 1 0.5 1A0.5 0.5 0 0 1 1 0.5A1.5 1.5 0 0 0 2.5 -1A2 2 0 0 0 -1.5 -1A0.5 0.5 0 0 0 -1 -0.5A0.5 0.5 0 0 0 -0.5 -1A1 1 0 0 1 1.5 -1A0.5 0.5 0 0 1 1 -0.5A0.5 0.5 0 0 1 0.5 -1", fill: "none", stroke: "currentColor", "stroke-width": ".5", "stroke-linecap": "round" }));

/** The units of a level as leaves, in a block round the middle. Units of one subject stand side by side. */
function leaves(level) {
  const count = level.units.length, wide = 680;
  const step = count > 900 ? 8.4 : count > 200 ? 13 : count > 60 ? 19 : 28;
  const across = Math.min(Math.floor(wide / step), Math.ceil(count / ({ 1: 23, 2: 9, 3: 3 }[level.n] ?? 1))), down = Math.ceil(count / across);
  const order = STATES.map(([s]) => s), high = step * 1.18;
  const units = level.units.toSorted((a, b) => a.subject.localeCompare(b.subject) || order.indexOf(a.state) - order.indexOf(b.state));
  const picture = svg("svg", { class: "leaves", viewBox: `${-wide / 2} 0 ${wide} ${down * high}`, role: "img", "aria-label": `${level.name}: ${counted(level.units)}` });
  units.forEach((u, i) => {
    const x = (Math.floor(i / down) - (across - 1) / 2) * step, y = (i % down + .5) * high;
    const leaf = svg("path", { d: LEAF, transform: `translate(${x.toFixed(1)} ${y.toFixed(1)}) rotate(${((i * 47) % 50) - 25}) scale(${(step * .52).toFixed(2)})`, "vector-effect": "non-scaling-stroke", class: `leaf--${u.state}${subject && u.subject !== subject ? " leaf--dim" : ""}` });
    const holder = u.path ? svg("a", { href: u.path, tabindex: "-1" }, leaf) : leaf;
    holder.unit = u;
    picture.append(holder);
  });
  return picture;
}
const tally = (units) => Object.fromEntries(STATES.map(([s]) => [s, units.filter((u) => u.state === s).length]));
const counted = (units) => { const t = tally(units); return STATES.filter(([s]) => t[s]).map(([s, name]) => `${n(t[s])} ${name.toLowerCase()}`).join(", "); };
const mine = (units) => (subject ? units.filter((u) => u.subject === subject) : units);

function sum(units, what = "online") {
  const t = tally(units), written = units.length - t.planned;
  return h("div.sum", {}, h("div", {}, h("b", {}, n(t.online)), ` ${what}`), t.ready > 0 && h("div", {}, `${n(t.ready)} ${t.ready === 1 ? "waits" : "wait"} for you`), t.passing > 0 && h("div", {}, `${n(t.passing)} ${t.passing === 1 ? "passes" : "pass"} without you`), t.waiting > 0 && h("div", {}, `${n(t.waiting)} not finished`), t.rework > 0 && h("div", {}, `${n(t.rework)} being reworked`), t.planned > 0 && h("div", {}, `${n(t.planned)} planned`), !written && !t.planned && "none");
}
const share = (a, b, of) => h("div.bar", {}, h("i", { style: `width:${(a / of) * 100}%` }), h("i", { style: `width:${(b / of) * 100}%` }));

let levels = null;
function project() {
  if (S.atoms && !levels) { get("levels").then((l) => { levels = l; if (levels) draw(); }); return [h("h1", {}, "The project"), h("p.lead", {}, "One moment.")]; }
  if (!S.atoms) return [h("h1", {}, "The project"), h("p.lead", {}, "The numbers appear when everything has been fetched once.")];
  const subjects = [...new Set(levels.flatMap((l) => l.units.map((u) => u.subject)))].sort((a, b) => (a === "Mathematics") - (b === "Mathematics") || a.localeCompare(b));
  const { online, written } = S.atoms, pages = levels.at(-1), upper7 = levels.slice(0, -1);
  const row = (name, units) => h("tr", {}, h("th", { scope: "row" }, name), [...levels].map((l) => { const own = units(l), t = tally(own); return h("td", {}, own.length ? [n(t.online), h("small", {}, ` / ${n(own.length)}`)] : h("s", {}, "·")); }));
  return [
    h("h1", {}, "The project"),
    h("p.lead", {}, "Every unit of the plan is a leaf. From the ground up: the statements, the pages that teach them, and what is built from those."),
    h("div.key", {}, STATES.map(([s, name]) => h("span", {}, svg("svg", { viewBox: "-1.2 -1.2 2.4 2.4" }, svg("path", { d: LEAF, class: `leaf--${s}`, "vector-effect": "non-scaling-stroke" })), name)),
      h("select", { "aria-label": "Subject", onchange(e) { subject = e.target.value; draw(); } }, h("option", { value: "" }, "All subjects"), subjects.map((s) => h("option", { value: s, selected: s === subject }, s === "Mathematics" ? "Across subjects" : s)))),
    h("div.crown", { onpointermove: tip, onpointerleave: tip },
      upper7.map((l) => h("section.level", {}, h("div", {}, h("h2", {}, h("b", {}, l.n), l.name), h("p", {}, l.says)), leaves(l), sum(mine(l.units)))),
      h("section.level.level--ground", {},
        h("div", {}, h("h2", {}, h("b", {}, "0"), "The ground"), h("p", {}, "statements, definitions, proofs and examples, each with its links")),
        h("div.ground", {},
          h("div", {}, h("span.small", {}, `Atoms: ${n(online.atoms)} online, ${n(written.atoms - online.atoms)} more written`), share(online.atoms, written.atoms - online.atoms, written.atoms)),
          h("div", {}, h("span.small", {}, `Proofs of the library certified in Lean: ${n(written.certified)} of ${n(written.proofs)}`), share(written.certified, 0, written.proofs)),
          h("div", {}, h("span.small", {}, "Atoms with a full page of their own"), leaves({ ...pages, name: "Full pages" }))),
        h("div", {}, h("div.sum", {}, h("div", {}, h("b", {}, n(online.atoms)), " atoms online")), sum(mine(pages.units), "full pages online")))),
    h("section.wide", {}, h("h2", {}, "By subject"),
      h("table", {}, h("thead", {}, h("tr", {}, h("th", {}, "Online, of all that are planned"), levels.map((l) => h("th", { scope: "col" }, l.name)))),
        h("tbody", {}, subjects.map((s) => row(h("button", { onclick() { subject = s === subject ? "" : s; draw(); scrollTo({ top: 0, behavior: "smooth" }); } }, s === "Mathematics" ? "Across subjects" : s), (l) => l.units.filter((u) => u.subject === s))), row("Together", (l) => l.units)))),
    h("div.two", {},
      h("section", {}, h("h2", {}, "Astra"), h("table", {}, h("tbody", {}, [["At work now", S.astra.working], ["Pieces finished in the last day", S.astra.day], ["Findings that Claude must answer", S.astra.ours], ["Proofs without a certificate", S.astra.lacks.proof ?? 0], ["Examples without a certificate", S.astra.lacks.witness ?? 0], ["Solutions without a certificate", S.astra.lacks.solution ?? 0]].map(([a, b]) => h("tr", {}, h("th", { scope: "row" }, a), h("td", {}, n(b))))))),
      h("section", {}, h("h2", {}, "Open pull requests"), S.pulls.length ? h("table", {}, h("tbody", {}, S.pulls.map((p) => h("tr", {}, h("th", { scope: "row" }, h("a", { href: web(p.url), target: "_blank", rel: "noopener" }, p.title)), h("td.small", {}, p.texts ? `${p.ready} of ${p.texts} ready` : ""))))) : h("p.quiet", {}, "None."),
        S.board.costs && h("div", { style: "margin-top:48px" }, h("h2", {}, "What it costs"), h("table", {}, h("tbody", {}, S.board.costs.map((c) => h("tr", {}, h("th", { scope: "row" }, c.what), h("td", {}, c.much))))), S.board.note && h("p.small", { style: "margin-top:12px" }, S.board.note)))),
  ];
}

let label = null;
/** Says beside the pointer which unit a leaf stands for. */
function tip(e) {
  const unit = e.type === "pointermove" && (e.target.unit ?? e.target.parentNode?.unit);
  if (!unit) { label?.remove(); label = null; return; }
  if (label?.unit !== unit) {
    label?.remove();
    label = h("div.tip", {}, rich(unit.title), h("small", {}, `${unit.subject === "Mathematics" ? "Across subjects" : unit.subject} · ${STATES.find(([s]) => s === unit.state)[1]}`));
    label.unit = unit;
    document.body.append(label);
  }
  label.style.left = `${Math.min(e.clientX + 14, innerWidth - label.offsetWidth - 12)}px`;
  label.style.top = `${e.clientY + 18 + label.offsetHeight > innerHeight ? e.clientY - label.offsetHeight - 12 : e.clientY + 18}px`;
}


// ---- going online ----

const HOW = { read: "You read it", listed: "You approved it from the list", batch: "Passed with its batch, not read by you", automatic: "Automatic, not read by you", linked: "Only a link to a reading was added", unrecorded: "Before the log was kept" };
const day = (at, more = {}) => new Date(at).toLocaleString("en-GB", { weekday: "long", day: "numeric", month: "long", hour: "2-digit", minute: "2-digit", ...more });

/** The groups that are ticked in Review, each with its mark: they are kept until they are marked as ready, also when the page is opened again. */
const taken = new Map(JSON.parse(localStorage.getItem("desk-groups") ?? "[]"));
const keep = () => localStorage.setItem("desk-groups", JSON.stringify([...taken]));
const open = new Set(); // the subjects whose groups are shown
const unfolded = {}; // the entries of the groups that are open, once they were asked for

/** When what is handed over now goes online: every evening at 22:00 in Rome. */
function evening() {
  const hour = Number(new Date().toLocaleString("en-GB", { timeZone: "Europe/Rome", hour: "2-digit", hour12: false }));
  return `${hour >= 22 ? "tomorrow" : "today"} at 22:00`;
}
const called = (id) => S.groups?.find((g) => g.id === id)?.title ?? named(id);

const groupsLeft = () => (S.groups ?? []).filter((g) => !g.given);
/** The ticked groups. One that has changed since loses its tick. */
function ticked() {
  const left = groupsLeft();
  for (const [id, mark] of taken) if (!left.some((g) => g.id === id && g.mark === mark)) taken.delete(id);
  keep();
  return left.filter((g) => taken.has(g.id));
}
const groupsWanted = () => { const needed = new Set(Object.values(S.waits ?? {}).flat()); return groupsLeft().filter((g) => needed.has(g.id)); };
const pick = (some, on = true) => { for (const g of some) on ? taken.set(g.id, g.mark) : taken.delete(g.id); keep(); draw(); };
const box = (some, words) => { const on = some.every((g) => taken.has(g.id)); return h("input.tick", { type: "checkbox", checked: on, indeterminate: !on && some.some((g) => taken.has(g.id)), "aria-label": words, onchange: () => pick(some, !on) }); };
const much = (g) => [g.new > 0 && `${n(g.new)} new`, g.changed > g.small && `${n(g.changed - g.small)} changed`, g.states > 0 && `${n(g.states)} ${g.states === 1 ? "statement reads" : "statements read"} differently`, g.small > 0 && `${n(g.small)} changed out of sight`, g.held > 0 && `${n(g.held)} left out, without a certificate`].filter(Boolean).join(" · ");
const total = (some) => much(Object.fromEntries(["new", "changed", "small", "states", "held"].map((k) => [k, some.reduce((sum, g) => sum + (g[k] ?? 0), 0)])));
const block = (g) => h("details.entry.block", { open: g.id in unfolded, async ontoggle(e) {
  if (!e.target.open) return void delete unfolded[g.id];
  if (g.id in unfolded) return;
  unfolded[g.id] = await fetch(`/_desk/api/groups?id=${encodeURIComponent(g.id)}`).then((r) => r.json()).catch(() => []);
  draw();
} },
  h("summary", {}, g.given ? h("span") : box([g], `Choose ${g.title}`), h("span.text__title", {}, rich(g.title)), h("span.small", {}, g.given ? { marked: "Marked, not handed over yet", handed: "Claude has it" }[g.given] : much(g))),
  h("p.small", {}, g.why),
  unfolded[g.id]?.length > 0 && h("ul.names", {}, unfolded[g.id].map((e) => h("li", {}, h("a", { href: web(e.path ?? `/atom/${e.name}`), target: "_blank", rel: "noopener" }, rich(e.title ?? e.name)), h("span.small", {}, e.states ? "reads differently" : e.new ? "new" : e.small ? "nothing a reader sees" : "changed")))));
/** Many groups are folded away under one line; `key` remembers whether they are shown. */
const folded = (key, some) => (some.length < 6 ? h("div", {}, some.map(block)) : h("details.entry.fold", { open: open.has(key), ontoggle(e) { if (e.target.open === open.has(key)) return; e.target.open ? open.add(key) : open.delete(key); draw(); } }, h("summary", {}, h("span", {}, total(some)), h("span.small", {}, open.has(key) ? "Hide them" : "Show them")), some.map(block)));

/** What a release brings besides texts, below "Passing without you". Nothing of it goes online unless it is chosen here. */
function besides() {
  const left = groupsLeft(), wanted = groupsWanted(), some = ticked();
  if (!left.length) return null;
  return [
    h("h2.besides", {}, "The library and the site"),
    h("p.lead", {}, "What a release would bring besides texts. It probably needs none of your attention, but nothing of it goes online until you choose it. What you choose joins the list in “Going online”."),
    h("div.row", { style: "margin-top:20px" }, h("label.all", {}, box(left, "Choose all groups"), `Choose all ${n(left.length)} groups`), wanted.length > 0 && h("button.plain", { onclick: () => pick(wanted) }, `Only the ${n(wanted.length)} that your texts wait for`)),
    wanted.length > 0 && h("section.group", {}, h("header", {}, h("h3", {}, "Your texts wait for these"), h("label.all", {}, box(wanted, "Choose the groups that texts wait for"), many(wanted.length, "group"))), h("div", {}, wanted.map(block))),
    [...Map.groupBy(left.filter((g) => !wanted.includes(g)), (g) => g.subject ?? "The site itself")].map(([subject, own]) => h("section.group", {}, h("header", {}, h("h3", {}, subject), h("label.all", {}, box(own, `Choose all in ${subject}`), many(own.length, "group"))), folded(subject, own))),
    some.length > 0 && !chosen.size && h("div.together", { role: "region", "aria-label": "The chosen groups" }, h("p", {}, `${upper(many(some.length, "group"))} chosen`), h("a.button.button--light", { href: "#online" }, "See them in Going online"), h("button.plain", { onclick: () => pick(some, false) }, "Clear")),
  ];
}

/** The next release, whole: one yes lets it go. */
function online() {
  const go = S.release ?? [], held = those("approved").filter((t) => !t.passes), given = Object.values(S.releases ?? {}).sort((a, b) => b.at.localeCompare(a.at))[0];
  const some = ticked(), marked = (S.groups ?? []).filter((g) => g.given), wanted = groupsWanted().filter((g) => !taken.has(g.id)), groups = new Set((S.groups ?? []).map((g) => g.id));
  const key = (texts) => texts.filter((t) => !/^(entries|site):/.test(t.id)).map((t) => t.id + t.mark).sort().join();
  const same = given && !some.length && key(given.texts) === key(go);
  const missing = (t) => (S.waits?.[t.id] ?? []).filter((id) => !taken.has(id)), stuck = go.filter((t) => missing(t).length);
  const row = (t) => h(t.path ? "a.text" : "div.text.text--two", { href: t.path }, h("span.text__title", {}, rich(t.title), missing(t).length > 0 && h("small.after", {}, `Waits for ${missing(t).map((id) => `“${called(id)}”${groups.has(id) ? ", a group you have not chosen" : ""}`).join("; ")}`), t.code && h("small.after", {}, "Its pull request also changes the site itself. A release takes that only once it is merged, so this text may have to wait.")), h("span.small", {}, t.why ?? stand(t)));
  const all = go.length + some.length;
  const open = (S.batches ?? []).map((b) => ({ ...b, left: S.texts.filter((t) => t.batch === b.name && t.asked && t.standing !== "approved").length, mates: S.texts.filter((t) => t.batch === b.name && !t.asked).length })).filter((b) => b.left);
  const count = (how) => go.filter((t) => how.includes(t.how)).length;
  return [
    h("h1", {}, "Going online"),
    h("p.lead", {}, "This is the next release. Nothing in it goes online until you say yes, and one yes covers the whole list. A text you do not want yet: comment on it, and it leaves the list. More is added in “Review”: approve a text, or choose a group."),
    h("p.when", {}, `What you hand over goes online ${evening()} in Rome, or earlier if you tell Claude so.`),
    h("div.gate", {}, h("div", {}, h("b", {}, n(count(["read", "listed"]))), h("p", {}, "approved by you")), h("div", {}, h("b", {}, n(count(["batch"]))), h("p", {}, "passed with a batch, not read by you")), h("div", {}, h("b", {}, n(count(["automatic"]))), h("p", {}, "automatic, not read by you"))),
    h("div.row", { style: "margin-top:26px" },
      all > 0 && !same && twice(`Mark ${[go.length && many(go.length, "text"), some.length && many(some.length, "group")].filter(Boolean).join(" and ")} as ready`, "Sure? Press again", async () => { if (await send("release", { texts: go, groups: some.map(({ id, mark }) => ({ id, mark })) })) { taken.clear(); keep(); await load(); say("Your yes is kept. Hand it to Claude now."); hand(); } }, "button.button--main"),
      same && h("p", {}, given.handed ? `Claude has your yes for this list. What is not online yet goes online ${evening()}.` : "You said yes to this list. Hand it to Claude."),
      same && !given.handed && h("button.plain", { onclick: () => send("hold") }, "Take it back"),
      S.online && h("p.small", {}, `The site online is as of ${day(S.online.at)}.`)),
    stuck.length > 0 && h("p.small", { style: "margin-top:14px" }, `${upper(many(stuck.length, "text"))} on this list ${stuck.length === 1 ? "links to something that is not online yet and stays" : "link to something that is not online yet and stay"} behind until that goes online too. Each says what it waits for. `, wanted.length > 0 && h("button.plain", { onclick: () => pick(wanted) }, `Choose the ${many(wanted.length, "group")} they wait for`)),
    open.map((b) => h("p.small", { style: "margin-top:14px" }, `“${b.name}”: ${many(b.left, "drawn text")} left to read, then ${n(b.mates)} more can pass.`)),
    Object.entries(HOW).map(([how, name]) => { const some = go.filter((t) => t.how === how); return some.length > 0 && h("section.group", { style: "margin-top:32px" }, h("header", {}, h("h2", {}, name), h("p.small", {}, many(some.length, "text"))), h("div", {}, some.map(row))); }),
    some.length > 0 && h("section.group", { style: "margin-top:32px" }, h("header", {}, h("h2", {}, "The library and the site"), h("p.small", {}, `${upper(many(some.length, "group"))} you chose`), h("button.plain", { onclick: () => pick(some, false) }, "Take them off")), folded("chosen", some)),
    marked.length > 0 && h("section.group", { style: "margin-top:32px" }, h("header", {}, h("h2", {}, some.length ? "Marked before" : "The library and the site"), h("p.small", {}, `${upper(many(marked.length, "group"))} you marked, as they are now`)), folded("marked", marked)),
    held.length > 0 && h("section.group", {}, h("header", {}, h("h2", {}, "Approved, held back"), h("p.small", {}, "Not finished, or being reworked")), h("div", {}, held.map((t) => row({ ...t, why: null })))),
    !go.length && h("p.nothing", { style: "margin-top:48px" }, "No text is ready to go online."),
  ];
}


// ---- published ----

let log = null, names = null, sought = "", shown = 12;
const diffs = {}; // what a release changed in a text, once it was asked for
const named = (id) => names?.[id] ?? id.split(":")[1];

function published() {
  if (!log) {
    Promise.all([get("log"), get("names")]).then(([rows, all]) => { names = all; log = rows ?? []; if (location.hash === "#published") draw(); });
    return [h("h1", {}, "Published"), h("p.lead", {}, "Opening the log.")];
  }
  const of = Map.groupBy(log.filter((e) => e.text), (e) => e.release), fits = (e) => !sought || named(e.text).toLowerCase().includes(sought) || e.text.includes(sought);
  const all = log.filter((e) => e.at).reverse().map((r) => ({ ...r, texts: (of.get(r.release) ?? []).filter(fits) })).filter((r) => r.texts.length || !sought);
  return [
    h("h1", {}, "Published"),
    h("p.lead", {}, "Everything that went online, was changed there or was taken down: when, by which route, and who had approved it. Before 27 December nobody kept a log, so those lines come from the history of the site and give no approvals."),
    h("input.seek", { type: "search", placeholder: "A title or a name", "aria-label": "Find a text in the log", value: sought, oninput(e) { sought = e.target.value.trim().toLowerCase(); shown = 12; draw(); } }),
    all.slice(0, shown).map((r) => h("section.group", {},
      h("header", {}, h("h2", {}, day(r.at, { weekday: undefined })), h("p.small", {}, `${r.texts.length ? many(r.texts.length, "text") : "The site itself, no text"}${r.time === "merge" ? ", at the time of its merge" : ""}`), Object.values(r.atoms).some(Boolean) && h("p.small", {}, `Atoms: ${n(r.atoms.new)} new, ${n(r.atoms.changed)} changed, ${n(r.atoms.withdrawn)} withdrawn`)),
      h("div", {}, (sought ? r.texts : r.texts.slice(0, 40)).map((e) => entry(e)), !sought && r.texts.length > 40 && h("p.small", { style: "margin-top:12px" }, `and ${n(r.texts.length - 40)} more. Look for one above.`)))),
    all.length > shown && h("button.button", { style: "margin-top:24px", onclick() { shown += 24; draw(); } }, "Older ones"),
    !all.length && h("p.nothing", {}, "Nothing in the log fits."),
  ];
}
function entry(e) {
  const key = `${e.release} ${e.text}`;
  const box = h("details.entry", { open: key in diffs }, h("summary", {}, h("span.text__title", {}, rich(named(e.text))), h("span.small", {}, `${upper(e.how)} · ${HOW[e.approved]}`)),
    e.why && h("p.small", {}, `Route: ${{ yours: "yours", lot: "by lot", automatic: "automatic" }[e.route]}. ${e.why}`),
    e.look?.length > 0 && h("p.small", {}, `You were asked: ${e.look.join(" ")}`),
    e.lean && h("p.small", {}, `Lean: ${many(e.lean.certified, "claim")} of its own certified${e.lean.open ? `, ${n(e.lean.open)} open` : ""}. `, e.astra ? h("a", { href: web(e.astra), target: "_blank", rel: "noopener" }, "Astra's review") : e.approved === "unrecorded" ? "What Astra had read then is not recorded." : "No review by Astra."),
    h("p.small", {}, `Version ${(e.version ?? e.before).slice(0, 10)}${e.before && e.version ? `, before it ${e.before.slice(0, 10)}` : ""}, release ${e.release.slice(0, 9)}.`),
    e.how === "changed" && (diffs[key] !== undefined ? h("pre.diff", {}, diffs[key] ?? "This change is not in the copy on this computer, or only files beside the text changed.") : h("button.plain", { async onclick() { const got = await fetch(`/_desk/api/changed?text=${encodeURIComponent(e.text)}&release=${e.release}`).then((r) => r.json()).catch(() => ({})); diffs[key] = got.diff || null; draw(); } }, "What changed")));
  return box;
}
async function copy(words) {
  try { await navigator.clipboard.writeText(words); } catch { say("The browser did not allow copying. Select the words and copy them."); return false; }
  say("Copied. Paste it into the thread with Claude.");
  return true;
}


// ---- handing over, and bringing in ----

function hand() {
  const { words, names } = S.hand, box = $("hand");
  box.replaceChildren(...[
    h("h2", {}, words ? "For Claude" : "Nothing new for Claude"),
    words ? [h("p.quiet", {}, "Copy this and paste it into the thread. The desk then remembers that Claude has it."), names.releases.length + names.verdicts.length > 0 && h("p.when", {}, `What you approved goes online ${evening()} in Rome if it is finished, or earlier if you tell Claude so.`)] : h("p.quiet", {}, "What you decide or write appears here."),
    words && h("pre", { tabIndex: 0 }, words),
    h("div.row", { style: "margin-top:18px" }, words && h("button.button.button--main", { async onclick() { if (await copy(words)) { await send("handed", { names }); box.close(); } } }, "Copy"),
      web(S.board.thread ?? "") && h("a", { href: S.board.thread, target: "_blank", rel: "noopener" }, "Open the thread"),
      h("label.plain", { style: "cursor:pointer" }, "Bring in a file from Claude", h("input", { type: "file", accept: ".json,application/json", hidden: true, onchange(e) { bring(e.target.files[0]); box.close(); } })),
      h("button.plain", { onclick: () => box.close(), style: "margin-left:auto" }, "Close"))].flat().filter(Boolean));
  box.showModal();
}
async function bring(file) {
  if (!file) return;
  let what;
  try { what = JSON.parse(await file.text()); } catch { return say("This is not a file from Claude."); }
  if (await send("bring", what)) { opened = undefined; say("Brought in."); }
}
addEventListener("dragover", (e) => { if (e.dataTransfer.types.includes("Files")) { e.preventDefault(); document.body.classList.add("dropping"); } });
addEventListener("dragleave", (e) => { if (!e.relatedTarget) document.body.classList.remove("dropping"); });
addEventListener("drop", (e) => { e.preventDefault(); document.body.classList.remove("dropping"); bring(e.dataTransfer.files[0]); });


/** What the desk fetches, and when. */
function fetching() {
  const box = $("hand"), { job } = S;
  box.replaceChildren(
    h("h2", {}, "What is new"),
    h("p", { style: "margin-top:12px" }, job.auto ? "While the desk is open, it looks every ten minutes for what the threads have pushed, and builds the site again in the background. You can go on reading." : "The desk fetches only when you ask it to."),
    job.step && h("p.small", { style: "margin-top:12px" }, `Now: ${job.step}. ${job.detail ?? ""}`),
    h("div.row", { style: "margin-top:22px" },
      h("button.button.button--main", { disabled: !!job.step, onclick() { send("refresh"); box.close(); } }, "Fetch now"),
      h("button.plain", { onclick() { send("auto", { on: !job.auto }); box.close(); } }, job.auto ? "Only when I ask" : "Do it by itself"),
      h("button.plain", { onclick: () => box.close(), style: "margin-left:auto" }, "Close")));
  box.showModal();
}


// ---- finding anything ----

/** ⌘K, or Ctrl K: every text of the plan, the views, and what can be done from anywhere. */
let finding = null, finds = 0;
const DOES = [["Today", "#today"], ["Review", "#review"], ["Still to verify", "#verify"], ["Beyond mathematics", "#beyond"], ["Project", "#project"], ["Going online", "#online"], ["Published", "#published"]];
async function find() {
  const box = $("find");
  if (box.open || $("hand").open) return;
  const list = h("ul", { role: "listbox", id: "found", "aria-label": "Results" }), field = h("input", { type: "search", role: "combobox", "aria-expanded": "true", "aria-controls": "found", placeholder: "Find a text, a page or an action", "aria-label": "Find a text, a page or an action", autocomplete: "off", spellcheck: false });
  let shown = [], at = 0;
  const mark = () => { [...list.children].forEach((li, i) => { li.setAttribute("aria-selected", String(i === at)); if (i === at) { li.scrollIntoView({ block: "nearest" }); field.setAttribute("aria-activedescendant", li.id); } }); if (!shown.length) field.removeAttribute("aria-activedescendant"); };
  const go = (x) => { box.close(); x.act ? x.act() : x.href.startsWith("#") ? (location.hash = x.href) : (location.href = x.href); };
  const show = () => {
    const typed = fold(field.value.trim()), hit = fits(field.value);
    const views = [...DOES.map(([title, href]) => ({ title, href, says: "Page of the desk" })), { title: "Hand to Claude", says: "Action", act: hand }, { title: "Fetch what is new", says: "Action", act: fetching }].filter((x) => hit(fold(x.title)));
    // A title that begins with the words comes first, then one that holds them at the beginning of a word.
    const rank = (x) => (x.fold.startsWith(typed) ? 0 : x.fold.includes(` ${typed}`) ? 1 : 2);
    shown = [...views, ...(typed ? (finding ?? []).filter((x) => hit(x.fold)).map((x) => [rank(x), x]).sort((a, b) => a[0] - b[0]).slice(0, 40).map(([, x]) => x) : [])];
    at = 0;
    list.replaceChildren(...shown.map((x, i) => h("li", { role: "option", id: `found-${i}`, onclick: () => go(x), onpointermove() { if (at !== i) { at = i; mark(); } } }, h("span", {}, rich(x.title)), h("small", {}, x.says))));
    if (!shown.length) list.append(h("li.quiet", {}, finding ? "Nothing fits." : "One moment."));
    mark();
  };
  field.oninput = show;
  field.onkeydown = (e) => {
    const step = { ArrowDown: 1, ArrowUp: -1 }[e.key];
    if (step && shown.length) { e.preventDefault(); at = (at + step + shown.length) % shown.length; mark(); }
    if (e.key === "Enter" && shown[at]) { e.preventDefault(); go(shown[at]); }
  };
  box.replaceChildren(field, list);
  box.onclick = (e) => { if (e.target === box) box.close(); };
  show();
  box.showModal();
  if (!finding) {
    const own = ++finds, all = levels ?? (await get("levels")) ?? [];
    if (own !== finds) return;
    const state = Object.fromEntries(STATES);
    finding = all.flatMap((l) => l.units.filter((u) => u.path).map((u) => ({ title: u.title, href: u.path, says: `${KIND[u.id.split(":")[0]] ?? "Text"} · ${u.subject} · ${state[u.state]}`, fold: fold(`${u.title} ${u.id}`) })));
    show();
  }
}
addEventListener("keydown", (e) => {
  if ((e.metaKey || e.ctrlKey) && !e.shiftKey && !e.altKey && e.key.toLowerCase() === "k") { e.preventDefault(); $("find").open ? $("find").close() : find(); }
  else if (e.key === "/" && !e.metaKey && !e.ctrlKey && !e.altKey && !document.querySelector("dialog[open]") && !e.target.matches("input, textarea, select")) { e.preventDefault(); const seek = $("view").querySelector("input.seek"); seek ? seek.focus() : find(); }
});


// ---- drawing ----

const VIEWS = { today, review, verify: () => verify({ S, draw, send, say, ago }), beyond, project, online, published };

function ago(at) {
  const minutes = Math.round((Date.now() - new Date(at)) / 6e4);
  return minutes < 2 ? "just now" : minutes < 90 ? `${minutes} minutes ago` : minutes < 2880 ? `${Math.round(minutes / 60)} hours ago` : `${Math.round(minutes / 1440)} days ago`;
}
function draw() {
  const view = VIEWS[location.hash.slice(1)] ? location.hash.slice(1) : "today";
  for (const a of document.querySelectorAll(".top nav a")) a.hash === `#${view}` ? a.setAttribute("aria-current", "page") : a.removeAttribute("aria-current");
  label?.remove();
  label = null;
  // A box in which someone is writing keeps its place and its cursor.
  const box = document.activeElement, typing = (box?.tagName === "TEXTAREA" || box?.matches("input.seek")) && [box.tagName.toLowerCase(), box.selectionStart, box.selectionEnd];
  $("view").replaceChildren(...VIEWS[view]().flat(9).filter(Boolean));
  if (typing) { const [kind, ...marks] = typing, again = $("view").querySelector(kind === "input" ? "input.seek" : kind); again?.focus({ preventScroll: true }); again?.setSelectionRange(...marks); }
  $("fresh").hidden = !S.fresher;
  if (S.fresher) $("fresh").replaceChildren("A newer desk is ready. Close this one, run ", h("code", {}, S.fresher.how), " in the folder of the library, and start it again.");
  const waiting = Object.values(S.hand.names).reduce((sum, x) => sum + x.length, 0);
  $("end").replaceChildren(
    h("button.top__find", { onclick: find, title: "Find a text, a page or an action", "aria-label": "Find anything", "aria-keyshortcuts": "Meta+K Control+K" }, h("kbd", {}, /Mac|iP/.test(navigator.platform) ? "⌘ K" : "Ctrl K")),
    h("button.small", { onclick: fetching }, S.job.step ? "Fetching" : S.job.at || S.at ? `Fetched ${ago(S.job.at ?? S.at)}` : "Fetch everything"),
    h("button.button", { onclick: hand }, waiting ? `Hand to Claude (${waiting})` : "Hand to Claude"));
  working(S.job);
}
function working(job) {
  const line = $("job");
  // A site that can be read needs no announcement that the next one is being built.
  const first = job.step && !job.up;
  line.hidden = !first && !job.failed;
  if (first) line.replaceChildren(`${job.step} `, h("b", {}, job.detail ?? ""), " The first time takes some minutes.");
  else if (job.failed) line.replaceChildren(h("details", {}, h("summary", {}, "Fetching what is new did not work. You see the last site that did. Why?"), h("pre", {}, job.failed)));
}
async function load() {
  const res = await fetch("/_desk/api/state").catch(() => null);
  if (!res?.ok) return;
  const before = S && new Map(S.texts.map((t) => [t.id, t.mark]));
  S = await res.json();
  log = levels = finding = null;
  forget();
  draw();
  const fresh = before?.size ? S.texts.filter((t) => !before.has(t.id)).length : 0, changed = before ? S.texts.filter((t) => before.has(t.id) && before.get(t.id) !== t.mark).length : 0;
  if (fresh || changed) say(`Fetched: ${[fresh && many(fresh, "new text"), changed && `${changed} changed`].filter(Boolean).join(", ")}`);
}

addEventListener("hashchange", () => { draw(); scrollTo(0, 0); $("view").focus({ preventScroll: true }); });
const events = new EventSource("/_desk/api/events");
events.addEventListener("data", load);
events.addEventListener("job", (e) => {
  const job = JSON.parse(e.data), { step: was, at, verifying: counting } = S?.job ?? {};
  if (!S) return;
  S.job = job;
  working(job);
  if (!!was !== !!job.step || at !== job.at || counting !== job.verifying) draw();
});
events.onerror = () => say("The desk is closed. Start it again to go on.");
addEventListener("pageshow", (e) => { if (e.persisted) load(); });
load();
