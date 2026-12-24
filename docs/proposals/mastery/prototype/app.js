// The three rooms: the reading with what is added to it, the pages, and coming back.
const KIND = { same: "The same, said differently", strong: "More general", weak: "A special case", next: "What rests on it", else: "The same thing in another setting", mixup: "Easily confused with it" };
const main = document.getElementById("main");

const teacher = (why) => { const n = el("aside", "teacher", `<b>Why this is here.</b> ${tx(why)}`); return n; };
const tableOf = (t) => { const w = el("div", "scroll"); w.tabIndex = 0; w.innerHTML = `<table>${t.head ? `<thead><tr>${t.head.map((h) => `<th>${tx(h)}</th>`).join("")}</tr></thead>` : ""}<tbody>${t.rows.map((r) => `<tr>${r.map((c, i) => (i ? `<td>${tx(c)}</td>` : `<th scope="row">${tx(c)}</th>`)).join("")}</tr>`).join("")}</tbody></table>`; return w; };
const linked = (id, name) => (id ? `<a href="${PAGES.some((p) => p.id === id) ? "#" + id : `${SITE}/atom/${id}`}">${tx(name)}</a>` : `<b>${tx(name)}</b>`);

function near(groups) {
  const box = el("div", "near");
  for (const k of ["same", "strong", "weak", "else", "mixup", "next"]) {
    if (!groups[k]) continue;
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

function block(b) {
  const out = [];
  if (b.h) out.push(el("h2", "", tx(b.h)));
  else if (b.stack) out.push(pile(b));
  else if (b.write) out.push(written(b));
  else if (b.table) out.push(tableOf(b.table));
  else if (b.near) out.push(near(b.near));
  else if (b.live) out.push(translates());
  else if (b.problem) out.push(problem(b.problem));
  else if (b.claim) out.push(el("section", "claim", `<h3>${tx(b.claim)}</h3>${md(b.say)}<details><summary>Proof</summary>${md(b.proof)}</details>`));
  else if (b.proofs) { const w = el("div", "proofs"); b.proofs.forEach(([t, p]) => w.append(el("section", "", `<h3>${tx(t)}</h3>${md(p)}`))); out.push(w); }
  else if (b.tech) { const dl = el("dl", "tech"); b.tech.forEach(([id, n, t]) => dl.append(el("dt", "", linked(id, n)), el("dd", "", tx(t)))); out.push(dl); }
  else if (b.keep) { const s = el("section", "keep", md(b.q)); s.append(input({ id: b.keep, size: "line", title: "Your guess", onChange: () => document.querySelectorAll(".kept").forEach((k) => k.fill()) })); out.push(s); }
  else if (b.kept) { const s = el("section", "kept"); s.fill = () => { const v = mem.answers[b.kept]; s.hidden = !(v && v.source.trim()); if (!s.hidden) s.innerHTML = `<p class="tip">${tx(b.say)}</p><blockquote>${md(v.source)}</blockquote>`; }; s.fill(); out.push(s); }
  else if (b.cover) { const s = el("section", "keep", `<p>${tx(b.cover)}</p>`); s.append(btn(b.button, "go", () => { document.querySelectorAll(`[data-under="${b.covers}"]`).forEach((n) => (n.hidden = false)); s.lastChild.remove(); })); out.push(s); }
  else if (b.say) { const d = el("div", "added", md(b.say)); out.push(d); }
  if (b.why) out.push(teacher(b.why));
  return out;
}

/* The reading. Its own text is laid out as written; ADD says what stands where. */
function reading() {
  const page = el("article", "page reading"), notes = {};
  let src = TEXT.body.replace(/^\[\^([\w-]+)\]: ([\s\S]*?)(?=\n\n(?! )|\n*$(?![\s\S]))/gm, (_, k, t) => { notes[k] = t.replace(/!\[\w+\]\n?\s*/g, "").replace(/\n\s+/g, "\n"); return ""; });
  page.append(el("p", "kind", "A reading, with what was added to it"), el("h1", "", tx(TEXT.title)));
  const put = (key) => { const a = ADD[key]; if (a) a.forEach((b) => block(b).forEach((n) => add(n, true))); return !!a; };
  let under = "", pauses = 0, dest = page;
  const add = (n, own) => { if (own) n.classList.add("new"); if (under) { n.dataset.under = under; n.hidden = true; } dest.append(n); };
  const para = (text) => {
    const used = [], html = md(text.replace(/\[([^\]]+)\]\[\^([\w-]+)\]/g, (_, t, k) => { used.push(k); return t + `\u0002${k}\u0002`; }));
    const d = el("div", "para", html.replace(/\u0002([\w-]+)\u0002/g, () => `<sup>∘</sup>`));
    used.forEach((k) => d.append(el("aside", "note", md(notes[k] || ""))));
    return d;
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
      if (a) s.append(el("details", "", `<summary>An answer</summary>${md(a)}`));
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
      add(para(c)); if (key) put(key);
    }
  }
  add(el("h3", "", "Three more"), true);
  PROPOSED.forEach((p) => add(problem(p), true));
  add(teacher("The reading’s own problems practise the criterion, transversals and the index. None of them asks whether the learner can do what the reading promises: say what becomes of each half of the proof for a set that is no subgroup. The first of these does, and the second repairs a statement that the reading only refutes."), true);
  page.append(el("h2", "new", "At the end of the inquiry"), el("p", "new", "These belong after the last reading of the inquiry, not after this one. They have no single answer. What good work looks like is said below each."));
  ASSIGN.forEach((a) => {
    const d = el("details", "problem new"), s = el("summary", "", tx(a.title)); d.append(s);
    d.addEventListener("toggle", () => { if (!d.open || d.childElementCount > 1) return; d.append(el("div", "", md(a.q)), input({ id: a.id, size: "proof", title: a.title }), el("h4", "", "What good work does"), el("ul", "", a.good.map((g) => `<li>${tx(g)}</li>`).join("")), ...(a.note ? [el("div", "", md(a.note))] : [])); });
    page.append(d, teacher(a.why));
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
  const page = el("article", "page"), all = [...Object.values(ADD).flat(), ...PAGES.flatMap((p) => p.blocks)].filter((b) => b.stack);
  const met = all.filter((b) => (mem.piles[b.stack] || { r: [] }).r.length);
  page.append(el("p", "kind", "Coming back"), el("h1", "", "Practise"),
    el("p", "", "One exercise at a time, from different pages and in no order. The page an exercise belongs to is named only afterwards. Every second one asks only which fact to use: that cannot be practised on the page of the fact itself."));
  const from = met.length ? met : all, slot = el("div"), chosen = mix(CHOOSE); let n = 0;
  const cards = (b) => [...(b.first || []), ...(b.more || []).map((m) => F[m])];
  const deal = () => {
    const box = el("section", "pile last"), foot = el("div", "next"), b = pick(from), odd = n % 2 === 1; let c = odd ? chosen[((n - 1) / 2) % chosen.length] : pick(cards(b)); if (typeof c === "function") c = c();
    n++;
    box.append(exercise(c, () => { if (!odd) foot.append(el("span", "tip", tx("From: " + b.about))); foot.append(btn("Next", "go", deal)); }), foot);
    slot.replaceChildren(box);
  };
  deal(); page.append(slot); return page;
}

const ROOMS = [["reading", "The reading"], ...PAGES.map((p) => [p.id, p.nav]), ["back", "Practise"]];
function route() {
  const at = decodeURIComponent(location.hash.slice(1)) || "reading", known = ROOMS.some(([k]) => k === at) ? at : "reading";
  document.getElementById("rooms").replaceChildren(...ROOMS.map(([k, t], i) => { const a = el("a", i === 1 ? "gap" : "", t); a.href = "#" + k; if (k === known) a.setAttribute("aria-current", "page"); return a; }));
  main.replaceChildren(known === "reading" ? reading() : known === "back" ? back() : atomPage(PAGES.find((p) => p.id === known)));
  window.scrollTo(0, 0);
}
const notes = document.getElementById("notes");
const setNotes = (on) => { document.body.classList.toggle("notes", on); notes.setAttribute("aria-pressed", on); mem.notes = on; save(); };
notes.addEventListener("click", () => setNotes(!mem.notes));
document.getElementById("clear").addEventListener("click", () => { mem.piles = {}; mem.answers = {}; save(); route(); });
addEventListener("hashchange", route);
setNotes(!!mem.notes); route();
