// The three rooms: the reading, the pages, and coming back.
const KIND = { same: "The same, said differently", strong: "More general", weak: "A special case", next: "What rests on it", else: "The same thing in another setting", mixup: "Easily confused with it" };
const main = document.getElementById("main");

const beside = (src) => el("div", "beside", side(src));
const tableOf = (t) => { const w = el("div", "scroll"); w.tabIndex = 0; w.innerHTML = `<table>${t.head ? `<thead><tr>${t.head.map((h) => `<th>${tx(h)}</th>`).join("")}</tr></thead>` : ""}<tbody>${t.rows.map((r) => `<tr>${r.map((c, i) => (i ? `<td>${tx(c)}</td>` : `<th scope="row">${tx(c)}</th>`)).join("")}</tr>`).join("")}</tbody></table>`; return w; };
const linked = (id, name) => (id ? `<a href="${PAGES.some((p) => p.id === id) ? "#" + id : `${SITE}/atom/${id}`}">${tx(name)}</a>` : `<b>${tx(name)}</b>`);

function near(groups) {
  const box = el("div", "near");
  for (const k of ["same", "strong", "weak", "else", "mixup", "next"]) {
    if (!groups[k]) continue;
    if (groups.beside && groups.beside[k]) box.append(beside(groups.beside[k]));
    box.append(el("h3", "", KIND[k]));
    const dl = el("dl");
    for (const n of groups[k]) {
      const [id, name, how, text] = k === "else" ? n : [n[0], n[1], null, n[2]];
      dl.append(el("dt", "", linked(id, name) + (how ? ` <i class="how">${tx(how)}</i>` : "")), el("dd", "", tx(text)));
      if (n[3] && k === "same") dl.lastChild.innerHTML += ` <a href="${SITE}/atom/${n[3]}">More</a>`;
    }
    box.append(dl);
  }
  return box;
}

// All the different translates of a set in Z/12, one row each.
function translates() {
  const box = el("div", "live"), out = el("div", "rows");
  clock(box, (S) => {
    const seen = new Map();
    for (let t = 0; t < 12 && S.length; t++) { const P = S.map((x) => (x + t) % 12).sort((a, b) => a - b); if (!seen.has(P.join())) seen.set(P.join(), { t, P }); }
    const rows = [...seen.values()], over = rows.some((a, i) => rows.some((b, j) => i < j && a.P.some((x) => b.P.includes(x))));
    out.innerHTML = rows.map(({ t, P }) => `<div class="strip"><span>${t} + S</span>${[...Array(12).keys()].map((x) => `<i class="${P.includes(x) ? "on" : ""}">${P.includes(x) ? x : ""}</i>`).join("")}</div>`).join("");
    out.append(el("p", "tip", S.length ? `${rows.length} different translate${rows.length > 1 ? "s" : ""}, ${over ? "and some overlap." : "and no two overlap."}` : "Choose at least one number."));
  }, [0, 4, 8]);
  box.append(out); return box;
}

function problem(p) {
  if (typeof p === "string") { const t = TEXT.problems[p]; p = { id: p, title: t.title, q: t.q.replace(/^\*(The setting|\([a-d]\))\*$/gm, (_, s) => (s[0] === "(" ? s : "")).replace(/\\underline\{\\qquad\\qquad\}/g, "\\ldots\\ldots"), sol: t.sol }; }
  const d = el("details", "problem"), s = el("summary", "", tx(p.title)); d.append(s);
  d.addEventListener("toggle", () => { if (d.open && d.childElementCount === 1) d.append(written({ write: p.id, size: "proof", q: p.q, hints: p.hints, model: p.sol }, true)); });
  return d;
}

// The proofs of one statement as one body, drawn by the site's own program when text.js is built.
function proofMap(view) {
  const f = el("figure", "proofs");
  for (const s of view.sizes) {
    const d = el("div", "proofs__in proofs__in--" + s.name, `<svg viewBox="0 0 ${s.width} ${s.height}" width="${s.width}" height="${s.height}" aria-hidden="true"><path class="proofs__soil" d="M0 ${s.ground}H${s.width}"/><path class="proofs__body" d="${s.body}" fill-rule="evenodd"/>${s.lines.map((l, i) => `<path class="proofs__line" d="${l}" style="opacity:${0.75 - i * 0.22}"/>`).join("")}</svg>`);
    d.style.cssText = `width:${s.width}px;height:${s.height}px`; d.setAttribute("role", "img"); d.setAttribute("aria-label", view.alt);
    const room = (r, cls) => { const i = r.html.indexOf("</svg>") + 1 && r.html.indexOf("</svg>") + 6, n = el("div", cls, r.html.slice(0, i) + tx(r.html.slice(i)).replace(/&lt;(\/?)(br|small|em)( ?\/?)&gt;/g, "<$1$2$3>")); n.style.left = r.left + "px"; n.style.top = r.top + "px"; if (r.width) n.style.width = r.width + "px"; if (r.tone) n.dataset.tone = r.tone; d.append(n); };
    s.rooms.forEach((r) => room(r, "proofs__room")); s.routes.forEach((r) => room(r, "proofs__route")); f.append(d);
  }
  if (view.caption) f.append(el("figcaption", "", tx(view.caption)));
  return f;
}

function block(b) {
  const out = [], note = b.drills ? DRILLS.piles[b.drills].note : b.why || b.side;
  if (note) out.push(beside(note));
  if (b.side) return out;
  if (b.h) out.push(el("h2", "", tx(b.h)));
  else if (b.drills) out.push(pile(b.drills));
  else if (b.map) out.push(proofMap(TEXT.map));
  else if (b.write) out.push(written(b));
  else if (b.table) out.push(tableOf(b.table));
  else if (b.near) out.push(near(b.near));
  else if (b.live) out.push(translates());
  else if (b.problem) out.push(problem(b.problem));
  else if (b.claim) out.push(el("section", "claim", `<h3>${tx(b.claim)}</h3>${md(b.say)}<details><summary>Proof</summary>${md(b.proof)}</details>`));
  else if (b.proofs) { const w = el("div", "ways"); b.proofs.forEach(([t, p]) => { const f = p.match(/^!\[([\w-]+)\]\s*/); w.append(el("section", "", `${f ? `<div class="beside">${side(f[0])}</div>` : ""}<h3>${tx(t)}</h3>${md(f ? p.slice(f[0].length) : p)}`)); }); out.push(w); }
  else if (b.tech) { const dl = el("dl", "tech"); b.tech.forEach(([id, n, t]) => dl.append(el("dt", "", linked(id, n)), el("dd", "", tx(t)))); out.push(dl); }
  else if (b.keep) { const s = el("section", "keep", md(b.q)); s.append(input({ id: b.keep, size: "line", title: "Your guess", onChange: () => document.querySelectorAll(".kept").forEach((k) => k.fill()) })); out.push(s); }
  else if (b.kept) { const s = el("section", "kept"); s.fill = () => { const v = mem.answers[b.kept]; s.hidden = !(v && v.source.trim()); if (!s.hidden) s.innerHTML = `<p class="tip">${tx(b.say)}</p><blockquote>${md(v.source)}</blockquote>`; }; s.fill(); out.push(s); }
  else if (b.cover) { const s = el("section", "keep", `<p>${tx(b.cover)}</p>`); s.append(btn(b.button, "go", () => { document.querySelectorAll(`[data-under="${b.covers}"]`).forEach((n) => (n.hidden = false)); s.lastChild.remove(); })); out.push(s); }
  else if (b.say) { const d = el("div", "added", md(b.say)); out.push(d); }
  return out;
}

/* The reading. Its own text is laid out as written; ADD says what stands where. */
function reading() {
  const page = el("article", "page reading"), notes = {};
  let src = TEXT.body.replace(/^\[\^([\w-]+)\]: ([\s\S]*?)(?=\n\n(?! )|\n*$(?![\s\S]))/gm, (_, k, t) => { notes[k] = (NOTE_FIGURES[k] ? `![${NOTE_FIGURES[k]}]\n` : "") + t.replace(/\n[ \t]+/g, "\n"); return ""; });
  page.append(el("p", "kind", "A reading"), el("h1", "", tx(TEXT.title)));
  const put = (key) => { const a = ADD[key]; if (a) a.forEach((b) => block(b).forEach((n) => add(n))); return !!a; };
  let under = "", pauses = 0, dest = page;
  const add = (n) => { if (under) { n.dataset.under = under; n.hidden = true; } dest.append(n); };
  const para = (text) => {
    const html = md(text.replace(/\[([^\]]+)\]\[\^([\w-]+)\]/g, (_, t, k) => `\u0002${t}\u0003${k}\u0004`));
    return el("div", "para", html.replace(/\u0002([\s\S]*?)\u0003([\w-]+)\u0004/g, (_, t, k) => `<span class="cue">${t}</span>${side(notes[k] || "", true)}`));
  };
  const chunks = src.trim().split(/\n(?=:::(?:atom|pause))|(?<=\n:::)\n/).flatMap((c) => (/^:::(atom|pause)/.test(c) ? [c] : c.split(/\n\s*\n/)));
  for (const raw of chunks) {
    const c = raw.trim(); let m;
    if (!c || c === ":::") continue;
    if ((m = c.match(/^:::atom (\S+) \| (.*)\n([\s\S]*?)\n:::$/))) {
      const mine = PAGES.some((p) => p.id === m[1]);
      const s = el("section", "atom", `<h3><a href="${mine ? "#" + m[1] : `${SITE}/atom/${m[1]}`}">${tx(m[2])}</a></h3>`); s.append(para(m[3])); add(s); put("atom:" + m[1]);
    } else if ((m = c.match(/^:::pause\n([\s\S]*?)\n:::$/))) {
      pauses++;
      if (put("pause:" + pauses)) continue;
      const [q, a] = m[1].split("\n+++\n"), s = el("section", "pause", md(q));
      if (a && ASK[pauses]) { const open = el("div", "after", md(a)); open.hidden = true; s.append(bubble(() => { open.hidden = false; }, 0), open); }
      else if (a) s.append(el("details", "", `<summary>An answer</summary>${md(a)}`));
      add(s);
    } else if ((m = c.match(/^::(\w+) (\S+)/))) {
      if (m[1] === "problem") add(problem(m[2]));
      else if (!put(m[1] === "check" ? m[2] : `${m[1]}:${m[2]}`)) console.warn("nothing for", c);
    } else if ((m = c.match(/^(##+) (.*)/))) {
      under = "";
      put("h:" + m[2]);
      if ((ADD["h:" + m[2]] || []).some((b) => b.covers === m[2])) under = m[2];
      add(el(m[1].length === 2 ? "h2" : "h3", "", tx(m[2])));
    } else {
      const key = Object.keys(ADD).find((k) => k.startsWith("p:") && c.startsWith(k.slice(2)));
      const with_ = (key && ADD[key]) || [];
      with_.filter((b) => b.side).forEach((b) => block(b).forEach(add));
      add(para(c)); with_.filter((b) => !b.side).forEach((b) => block(b).forEach(add));
    }
  }
  add(beside("*Two that keep the promise.* This reading set out to teach what becomes of each half of the proof for a set that is no subgroup. The first of these asks for it. The second repairs a statement that the text only refutes."));
  PROPOSED.forEach((p) => add(problem(p)));
  page.append(el("h2", "", "At the end of the inquiry"), el("p", "", "These belong after the last reading of the inquiry, not after this one. They have no single answer. What good work looks like is said below each."));
  ASSIGN.forEach((a) => {
    const d = el("details", "problem"), s = el("summary", "", tx(a.title)); d.append(s);
    d.addEventListener("toggle", () => { if (!d.open || d.childElementCount > 1) return; d.append(beside(a.why), el("div", "", md(a.q)), input({ id: a.id, size: "proof", title: a.title }), el("h4", "", "What good work does"), el("ul", "", a.good.map((g) => `<li>${tx(g)}</li>`).join("")), ...(a.note ? [el("div", "", md(a.note))] : [])); });
    page.append(d);
  });
  return page;
}

function atomPage(p) {
  const page = el("article", "page");
  page.append(el("p", "kind", p.kind), el("h1", "", tx(p.title)), el("div", "says", md(p.says)), el("p", "needs", tx(p.needs)));
  p.blocks.forEach((b) => block(b).forEach((n) => page.append(n)));
  page.append(el("p", "from", `How one comes to this, step by step: <a href="#reading">${tx(TEXT.title)}</a>`));
  return page;
}

/* Coming back: one exercise at a time, from everything that was practised, and which tool to take. */
function back() {
  const page = el("article", "page"), all = Object.keys(DRILLS.piles).filter((k) => !k.startsWith("practise")), met = all.filter((k) => (mem.piles[k] || { r: [] }).r.length);
  page.append(beside("*Why mixed?* On a page one knows which fact to use, because the page is about it. Here one has to find out, and that is a skill of its own. Every second question asks for nothing else."),
    el("p", "kind", "Coming back"), el("h1", "", "Practise"),
    el("p", "", "One question at a time, from different pages and in no order. The page it belongs to is named only afterwards."));
  const from = met.length ? met : all, slot = el("div"), tools = mixed(DRILLS.piles["practise#tools"].items); let n = 0;
  const next = () => {
    const box = el("section", "pile last"), foot = el("div", "next"), k = rand(from), odd = n % 2 === 1, c = drill(odd ? tools[((n - 1) / 2) % tools.length] : rand(DRILLS.piles[k].items)); n++;
    box.append(exercise(c, () => { if (!odd) foot.append(el("span", "tip", tx("From: " + DRILLS.piles[k].title))); foot.append(btn("Next", "go", next)); }), foot);
    slot.replaceChildren(box);
  };
  next(); page.append(slot); return page;
}

// With no margin beside the text, a note that a phrase calls stands after the paragraph and not inside it.
const wide = matchMedia("(min-width:1000px)");
function settle() {
  main.querySelectorAll(".para .side").forEach((n) => {
    const cue = (n.cue = n.cue || n.previousElementSibling), p = cue.closest("p,ul,ol") || cue.parentElement;
    if (wide.matches) return cue.after(n);
    let at = p; while (at.nextElementSibling && at.nextElementSibling.classList.contains("side")) at = at.nextElementSibling;
    at.after(n);
  });
}
wide.addEventListener("change", settle);

const ROOMS = [["reading", "The reading"], ...PAGES.map((p) => [p.id, p.nav]), ["back", "Practise"]];
function route() {
  const at = decodeURIComponent(location.hash.slice(1)) || "reading", known = ROOMS.some(([k]) => k === at) ? at : "reading";
  document.getElementById("rooms").replaceChildren(...ROOMS.map(([k, t], i) => { const a = el("a", i === 1 ? "gap" : "", t); a.href = "#" + k; if (k === known) a.setAttribute("aria-current", "page"); return a; }));
  main.replaceChildren(known === "reading" ? reading() : known === "back" ? back() : atomPage(PAGES.find((p) => p.id === known)));
  settle(); window.scrollTo(0, 0);
}
document.getElementById("clear").addEventListener("click", () => { mem.piles = {}; mem.answers = {}; mem.log = []; mem.seen = {}; save(); route(); });
addEventListener("hashchange", route);
route();
