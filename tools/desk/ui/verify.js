// "Still to verify": what is online without a finished review or a proof in Lean. verify.py finds it, gaps.mjs words it.
import { fits, fold, get, h, many, n, rich, web } from "./parts.js";

const STATES = [
  ["clear", "Fully verified"], ["proofs", "Reviewed, proofs missing"], ["again", "Astra has to look again"], ["never", "Never reviewed"], ["known", "Known faults online"],
];
const PARTS = {
  texts: ["Texts", null],
  entries: ["Library entries", "Statements, proofs, solutions, examples and counterexamples that no proof in Lean covers."],
  sentences: ["“Still open” sentences", "Each of these calls a question open or unknown, or an entry cites a paper of 2025 or 2026. Such a sentence can become false overnight, so it needs a fresh look before readers come."],
  narrow: ["Partial proofs", "Certificates that say themselves that they leave something out. They were found by their wording, so the list is a guide and not complete."],
};

const at = { part: "texts", state: "", gap: "", subject: "", words: "", most: 60, soon: false };
const chosen = new Set();
const open = new Set();
let R = null, asked = false; // the register, and whether it was asked for
const more = {}; // the other lists, once they were asked for

/** What was fetched is old: ask again the next time it is shown. */
export const forget = () => { asked = false; for (const k of Object.keys(more)) delete more[k]; };
const change = (what, draw) => { Object.assign(at, { most: 60 }, what); draw(); };

export function verify({ S, draw, send, say, ago }) {
  if (!asked) { asked = true; get("verify").then((r) => { R = r; draw(); }); }
  const head = h("h1", {}, "Still to verify");
  if (!R) return [head, h("p.lead", {}, S.job.unverified && !S.job.verifying ? `The desk could not look through what is online: ${S.job.unverified} It tries again after the next fetching.` : S.job.verifying || !S.register ? "The desk is looking through everything that is online. The first time takes two or three minutes; you can go on working." : "One moment.")];

  const all = R.texts, count = Object.fromEntries(STATES.map(([s]) => [s, all.filter((t) => t.state === s).length]));
  const mended = all.filter((t) => t.mends.length).length, left = all.length - count.clear;
  const top = [
    head,
    h("p.lead", {}, left ? `${n(left)} of the ${n(all.length)} texts online lack something: a finished review, a proof in Lean, or both. ${mended ? `The next release closes gaps in ${many(mended, "text")}.` : "Nothing in the working branch closes any of it yet."}` : "Every text online is fully verified."),
    h("div.whole", {}, STATES.map(([s, name]) => count[s] > 0 && h(`button.whole__part.whole--${s}`, { style: `flex-grow:${count[s]}`, title: `${name}: ${n(count[s])}`, "aria-label": `${name}: ${n(count[s])}`, "aria-pressed": String(at.state === s), onclick: () => change({ part: "texts", state: at.state === s ? "" : s }, draw) }))),
    h("div.whole__key", {}, STATES.map(([s, name]) => h("button", { "aria-pressed": String(at.state === s), onclick: () => change({ part: "texts", state: at.state === s ? "" : s }, draw) }, h(`i.whole--${s}`), name, h("b", {}, n(count[s]))))),
    course(R.days),
    h("div.pick", { role: "group", "aria-label": "Lists" }, Object.entries(PARTS).map(([key, [name]]) => h("button", { "aria-pressed": String(at.part === key), onclick: () => change({ part: key, subject: "" }, draw) }, name, h("i", {}, n(key === "texts" ? left : R[key]))))),
    PARTS[at.part][1] && h("p.small.about", {}, PARTS[at.part][1]),
  ];
  const foot = h("p.small.foot", {}, S.job.verifying ? "The desk is counting again now." : `${S.job.unverified ? `The last count failed: ${S.job.unverified} ` : ""}Counted ${ago(R.at)} from the repository and Astra's comments on GitHub. Online: ${R.online.slice(0, 9)}, working branch: ${R.next.slice(0, 9)}. A proof in Lean or a finished review does not say that you have read a text.`);
  return [...top, at.part === "texts" ? texts({ draw, send, say }) : others({ draw }), foot];
}

/** How the number of verified texts and of unproved entries has gone, day by day. */
function course(days) {
  if (days.length < 2) return null;
  const first = days[0], last = days.at(-1), since = new Date(first.day).toLocaleDateString("en-GB", { day: "numeric", month: "long" });
  const step = (a, b) => (b === a ? "no change" : `${b > a ? "+" : "−"}${n(Math.abs(b - a))}`);
  return h("p.small.about", {}, `Since ${since}: fully verified ${step(first.clear, last.clear)}, never reviewed ${step(first.never, last.never)}, library entries without a proof ${step(first.entries, last.entries)}.`);
}

const search = (draw, what) => h("input.seek", { type: "search", placeholder: what, "aria-label": what, value: at.words, oninput(e) { change({ words: e.target.value }, draw); } });
const choose = (names, all, draw) => h("select.choose", { "aria-label": all, onchange(e) { change({ subject: e.target.value }, draw); } }, h("option", { value: "" }, all), names.map(([value, count]) => h("option", { value, selected: value === at.subject }, `${value} (${n(count)})`)));
const tally = (rows, by) => [...Map.groupBy(rows, by)].map(([k, some]) => [k, some.length]).sort((a, b) => a[0].localeCompare(b[0]));
const further = (rows, draw) => rows.length > at.most && h("button.button", { style: "margin-top:24px", onclick: () => { at.most += 120; draw(); } }, `Show more of the ${n(rows.length - at.most)} left`);

function texts({ draw, send, say }) {
  const lacking = R.texts.filter((t) => (at.state ? t.state === at.state : t.gaps.length)), found = fits(at.words);
  const here = lacking.filter((t) => (!at.subject || t.subject === at.subject) && found(t.fold ??= fold(`${t.title} ${t.id} ${t.subject}`)) && (!at.soon || t.mends.length));
  const rows = here.filter((t) => !at.gap || t.gaps.includes(at.gap));
  for (const id of chosen) if (!rows.some((t) => t.id === id)) chosen.delete(id);
  const some = rows.filter((t) => chosen.has(t.id)), waiting = R.texts.filter((t) => t.wish);
  const ask = async (list, wish) => {
    if (!(await send("wish", { items: list.map(({ id, title }) => ({ id, title })), wish }))) return;
    chosen.clear();
    say(wish ? `${many(list.length, "text")} for Claude to do first. Hand it over when you are ready.` : "Taken back.");
  };
  const tick = (list, words) => { const on = list.length > 0 && list.every((t) => chosen.has(t.id)); return h("input.tick", { type: "checkbox", checked: on, indeterminate: !on && list.some((t) => chosen.has(t.id)), "aria-label": words, onchange() { for (const t of list) on ? chosen.delete(t.id) : chosen.add(t.id); draw(); } }); };
  const row = (t) => h("details.gap", { open: open.has(t.id), ontoggle(e) { if (e.target.open === open.has(t.id)) return; e.target.open ? open.add(t.id) : open.delete(t.id); if (e.target.open && !e.target.children[1]) e.target.append(inside(t, { send })); } },
    h("summary", {}, tick([t], `Choose ${t.title}`), h("span", {}, h("span.text__title", {}, rich(t.title)), h("span.gap__words", { "data-state": t.state }, t.words.join(" · ") || "Nothing is missing")),
      h("span.small", {}, t.wish ? h("b.first", {}, t.wish.handed ? "Claude does it first" : "First, not handed over") : null, t.mends.length > 0 && h("b.soon", { title: "This is mended in the working branch" }, t.left ? "Next release mends part" : "Next release mends it"), t.subject)),
    open.has(t.id) && inside(t, { send }));
  return [
    h("div.tools", {}, search(draw, "Find a title or a name"), choose(tally(lacking, (t) => t.subject), "All subjects", draw),
      R.texts.some((t) => t.mends.length) && h("label.all", {}, h("input.tick", { type: "checkbox", checked: at.soon, onchange(e) { change({ soon: e.target.checked }, draw); } }), "Mended by the next release")),
    h("div.kinds", { role: "group", "aria-label": "What is missing" }, Object.entries(R.kinds).map(([key, k]) => [key, k, here.filter((t) => t.gaps.includes(key)).length]).filter(([key, , c]) => c || at.gap === key).map(([key, k, c]) => h("button", { title: k.says, "aria-pressed": String(at.gap === key), onclick: () => change({ gap: at.gap === key ? "" : key }, draw) }, k.title, h("i", {}, n(c))))),
    h("div.row.found", {}, rows.length > 1 && h("label.all", {}, tick(rows, "Choose all of these"), `Choose all ${n(rows.length)}`), at.gap && h("p.small", {}, R.kinds[at.gap].says), !at.gap && waiting.length > 0 && h("p.small", {}, `${many(waiting.length, "text")} you want done first.`)),
    rows.length ? h("div.gaps", {}, rows.slice(0, at.most).map(row)) : h("p.nothing", {}, at.words || at.subject || at.gap ? "No text fits." : "Nothing is left to verify."),
    further(rows, draw),
    some.length > 0 && h("div.together", { role: "region", "aria-label": "The chosen texts" }, h("p", {}, `${n(some.length)} chosen`),
      some.some((t) => !t.wish) && h("button.button.button--light", { onclick: () => ask(some.filter((t) => !t.wish), "first") }, "Ask Claude to do these first"),
      some.some((t) => t.wish) && h("button.button.button--light", { onclick: () => ask(some.filter((t) => t.wish), null) }, "No longer first"),
      h("button.plain", { onclick() { chosen.clear(); draw(); } }, "Clear")),
  ];
}

/** What one text lacks, piece by piece. */
function inside(t, { send }) {
  const list = (title, some, item = (x) => rich(x)) => some.length > 0 && [h("h3", {}, title), h("ul", {}, some.map((x) => h("li", {}, item(x))))];
  const away = (url, words) => h("a", { href: web(url), target: "_blank", rel: "noopener" }, words);
  return h("div.gap__in", {},
    t.mends.length > 0 && h("p.small", {}, `Closed in the working branch, and online with the next release: ${t.mends.map((k) => R.kinds[k].title.toLowerCase()).join(", ")}.`),
    list("To settle", t.matters, (m) => [rich(m.say), " ", h("button.plain", { onclick: () => send("wish", { items: [{ id: `matter.${m.name}`, title: t.title }], wish: "settled" }) }, "This is settled")]),
    list("Taken on trust", t.trust, (x) => `“${x}”`),
    list("Entries of the library without a proof in Lean", t.bare, (id) => h("a", { href: `/atom/${id}`, target: "_blank" }, id)),
    list("Recent papers. Nobody here has checked their mathematics", t.papers, (p) => away(`https://arxiv.org/abs/${p}`, `arXiv ${p}`)),
    h("p.links", {}, t.path && h("a", { href: t.path }, "Open the page"), t.said && away(t.said, "Astra's last review"), t.asks > 0 && h("span.small", {}, `${many(t.asks, "sentence calls", "sentences call")} a question open`), h("span.small", {}, t.id)));
}

function others({ draw }) {
  const part = at.part;
  if (!more[part]) { get(`verify?part=${part}`).then((rows) => { more[part] = rows ?? []; draw(); }); return h("p.nothing", {}, "One moment."); }
  const by = part === "sentences" ? (r) => r.text.split(":")[0] : (r) => r.family, found = fits(at.words);
  const rows = more[part].filter((r) => (!at.subject || by(r) === at.subject) && found(r.fold ??= fold([r.id, r.title, r.text, r.sentence, r.scope].filter(Boolean).join(" "))));
  const page = (id) => (id.startsWith("atom:") ? `/atom/${id.slice(5)}` : R.texts.find((t) => t.id === id)?.path);
  return [
    h("div.tools", {}, search(draw, "Find words in this list"), choose(tally(more[part], by), part === "sentences" ? "All kinds" : "All families", draw)),
    h("p.small.found", {}, many(rows.length, "entry", "entries")),
    rows.slice(0, at.most).map((r) => h("div.gap.gap--one", {}, part === "entries" ? h("a.text__title", { href: `/atom/${r.id}`, target: "_blank" }, rich(r.title)) : h("p", {}, rich(r.sentence ?? r.scope)),
      h("p.small", {}, part === "sentences" ? h("a", { href: page(r.text), target: "_blank" }, `${r.text}, line ${r.line}`) : part === "narrow" ? h("a", { href: `/atom/${r.id}`, target: "_blank" }, r.id) : [r.kind.replace("-", " "), r.family, r.title !== r.id && r.id].filter(Boolean).join(" · "), r.soon && h("b.soon", {}, "Next release mends it")))),
    further(rows, draw),
  ];
}
