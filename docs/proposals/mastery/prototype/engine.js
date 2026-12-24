// The parts that every page is made of: mathematics in text, one exercise, a pile of exercises,
// one place to write, and what the browser remembers.

const SITE = "https://www.arche.academy";
const STORE = "arche-teaching-prototype";
const mem = (() => { try { return JSON.parse(localStorage.getItem(STORE)) || {}; } catch { return {}; } })();
mem.piles = mem.piles || {}; mem.answers = mem.answers || {}; mem.log = mem.log || []; mem.seen = mem.seen || {};
const save = () => { try { localStorage.setItem(STORE, JSON.stringify(mem)); } catch { /* private window: nothing is kept */ } };

const el = (tag, cls, html) => { const n = document.createElement(tag); if (cls) n.className = cls; if (html !== undefined) n.innerHTML = html; return n; };
const btn = (text, cls, fn) => { const b = el("button", cls); b.type = "button"; b.innerHTML = tx(text); b.addEventListener("click", fn); return b; };
const esc = (s) => s.replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;");

// Inline text: $…$, $$…$$, *…*, **…**, [text](address), [[atom]].
function tx(src) {
  const kept = [];
  const keep = (html) => `\u0001${kept.push(html) - 1}\u0001`;
  const math = (t, displayMode) => (window.katex ? katex.renderToString(t, { displayMode, throwOnError: false }) : esc(t));
  let s = String(src).replace(/\$\$([\s\S]+?)\$\$/g, (_, t) => keep(math(t, true))).replace(/\$([^$]+?)\$([,.;:?)]*)/g, (_, t, p) => keep(p && t.length < 22 ? `<span class="nb">${math(t, false)}${p}</span>` : math(t, false) + p));
  s = esc(s)
    .replace(/\[\[([\w.\-]+)\]\]/g, (_, id) => `<a href="${SITE}/atom/${id}">${esc(TEXT.titles[id] || id)}</a>`)
    .replace(/\[([^\]]+)\]\((\/|https:\/\/)([^)\s]+)\)/g, (_, t, h, u) => `<a href="${h === "/" ? SITE : ""}${h}${u}">${t}</a>`)
    .replace(/\*\*([^*]+)\*\*/g, "<b>$1</b>").replace(/\*([^*]+)\*/g, "<em>$1</em>");
  return s.replace(/\u0001(\d+)\u0001/g, (_, i) => kept[i]);
}
const fig = (name) => `<span class="figure">${TEXT.figures[name] || ""}</span>`;
// Paragraphs, lists, quotations, and pictures by name.
function md(src) {
  return src.trim().split(/\n\s*\n/).map((b) => {
    const f = b.match(/^!\[([\w-]+)\]$/); if (f) return fig(f[1]);
    if (/^> /.test(b) || b === ">") return `<blockquote>${tx(b.replace(/^> ?/gm, ""))}</blockquote>`;
    if (/^(- |\d+\. )/.test(b)) { const t = b[0] === "-" ? "ul" : "ol"; return `<${t}>${b.split(/\n(?=- |\d+\. )/).map((l) => `<li>${tx(l.replace(/^(- |\d+\. )/, ""))}</li>`).join("")}</${t}>`; }
    return `<p>${tx(b)}</p>`;
  }).join("");
}
// A note in the margin, beside the line where it stands in the text. `own` is a note that a phrase of the text calls.
const side = (src, own) => `<span class="side${own ? "" : " teach"}" role="note">${src.trim().replace(/^!\[([\w-]+)\]\s*/, (_, n) => fig(n)).split(/(?<=<\/svg>\s*<\/span>)|\n\s*\n/).filter((t) => t.trim()).map((t) => (t.startsWith("<span") ? t : `<span class="p">${tx(t.trim())}</span>`)).join("")}</span>`;

// For the options of a select, which can hold no typeset mathematics.
const flat = (s) => s.replace(/\$/g, "").replace(/\\,/g, " ").replace(/\\pi/g, "π").replace(/\\mathbb\{(\w)\}/g, "$1");

// An exercise of the reading, in the form used here.
function fromCheck(name) {
  const c = TEXT.checks[name], base = { q: c.question, why: c.explanation };
  if (c.form === "choice") return { ...base, form: "choice", many: c.choice.multiple, options: c.choice.options, key: c.choice.multiple ? c.choice.answer : c.choice.answer[0] };
  if (c.form === "table") return { ...base, form: "num", cols: c.table.columns, rows: c.table.rows.flatMap((r) => r.answers.map((key) => ({ label: r.label, key }))) };
  if (c.form === "blanks") return { ...base, form: "blanks", text: c.blanks.text, items: c.blanks.items };
  return { ...base, form: "order", items: c.order.items, key: c.order.answer };
}

const YESNO = ["Yes", "No", "Not sure"];
// The words of a family with one of its cases. A brace that is no slot, as in ^{-1}, stays.
const fill = (t, s) => t.replace(/\{([A-Za-z]+)\}/g, (m, k) => (k in s ? s[k] : m));
const rand = (list) => list[Math.floor(Math.random() * list.length)];
const mixed = (list) => list.map((x) => [Math.random(), x]).sort((a, b) => a[0] - b[0]).map((x) => x[1]);

// A drill whose numbers change: one of the cases that Lean has written, not met before as long as there are any.
function deal(name) {
  const f = DRILLS.families[name], met = (mem.seen[name] = mem.seen[name] || []);
  let left = f.cases.filter((c) => !met.includes(c.case));
  if (!left.length) { met.length = 0; left = f.cases; }
  if (f.draw === "variant") { const v = rand([...new Set(left.map((c) => c.variant))]); left = left.filter((c) => c.variant === v); }
  const c = rand(left); met.push(c.case);
  const say = (t) => fill(typeof t === "string" ? t : t[c.variant], c.slots);
  return card({ ...f, question: [say(f.question), (f.world_notes || {})[c.world], f.question_end].filter(Boolean).join(" "), explanation: say(f.explanation),
    options: c.options || f.options, notes: c.notes, rows: f.rows && f.rows.map((t) => fill(t, c.slots)), answer: c.answer }, { drill: name, case: c.case });
}
// A drill of the library, in the words of this file.
function card(d, from) {
  const c = { from, q: d.question, why: d.explanation, options: d.options, notes: d.notes, many: d.many, lines: d.lines, make: d.make, key: d.answer, form: d.form };
  if (d.form === "numbers") return { ...c, form: "num", rows: d.rows.map((label, i) => ({ label, key: d.answer[i] })) };
  if (d.form === "tool") return { ...c, form: "choice", q: d.question + " Which fact opens this?" };
  if (d.form === "yesno") return { ...c, options: YESNO, key: d.answer ? 0 : 1 };
  return { ...c, wide: d.many && d.options && d.options.length > 5 };
}
function drill(entry) {
  if (entry.family) return deal(entry.family);
  if (entry.check) return { ...fromCheck(entry.check.split(".").pop()), from: { drill: entry.check } };
  const id = entry.id || entry.use; return card(DRILLS.items[id], { drill: id });
}

/* One exercise. done(result) is called once with "right", "helped" or "wrong". */
function exercise(card, done) {
  const box = el("div", "ex"), work = el("div", "work"), act = el("div", "act"), after = el("div", "after");
  after.hidden = true; after.setAttribute("aria-live", "polite");
  box.append(el("div", "q", md(card.q)), work, act, after);
  let over = false, read = () => null, mark = () => {}, given = () => null;
  const finish = (result, extra = "") => {
    if (over) return; over = true;
    if (card.from) { mem.log.push({ ...card.from, result, given: result === "helped" ? null : given(), at: Date.now() }); mem.log.splice(0, mem.log.length - 1000); save(); }
    mark(result);
    work.querySelectorAll("button,input,select").forEach((x) => (x.disabled = true));
    act.remove(); after.hidden = false;
    const word = { right: "Right.", wrong: "Not yet.", helped: "The answer." }[result];
    box.classList.add("over");
    after.innerHTML = `<p><span class="verdict ${result}">${word}</span> ${extra ? tx(extra) : ""}</p>${md(card.why || "")}`;
    done(result);
  };
  const go = btn("Check", "go", () => { const r = read(); if (r) finish(r.ok ? "right" : "wrong", r.say); });
  go.disabled = true;
  const ready = () => (go.disabled = !read());
  act.append(go, btn("Show me", "link", () => finish("helped")));

  // Yes, no, or not sure: one press, and the answer opens.
  if (card.form === "yesno") {
    act.remove();
    work.append(bubble((i) => { given = () => i; finish(i === 2 ? "helped" : i === card.key ? "right" : "wrong", i === 2 ? `${YESNO[card.key]}.` : ""); }, card.key));
  }
  if (card.form === "choice") {
    const brief = card.options.every((o) => flat(o).length < 16);
    const list = el("div", "opts" + (card.wide ? " wide" : brief && !card.short ? " two" : card.short ? " short" : "")), on = new Set(), keys = [].concat(card.key);
    const bs = card.options.map((o, i) => {
      const b = btn(o, "opt", () => {
        if (card.many) { on.has(i) ? on.delete(i) : on.add(i); } else { on.clear(); on.add(i); }
        bs.forEach((x, j) => x.setAttribute("aria-pressed", on.has(j))); ready();
      });
      b.setAttribute("aria-pressed", "false"); list.append(b); return b;
    });
    if (card.many && !/Select all|Mark every/.test(card.q)) work.append(el("p", "tip", "Mark all that apply."));
    work.append(list);
    given = () => [...on];
    read = () => on.size && { ok: on.size === keys.length && keys.every((k) => on.has(k)), say: !card.many && card.notes ? card.notes[[...on][0]] : "" };
    mark = () => bs.forEach((b, i) => { if (keys.includes(i)) b.classList.add("key"); else if (on.has(i)) b.classList.add("miss"); });
  }
  if (card.form === "num") {
    const ins = card.rows.map((r, i) => {
      const l = el("label", "row"), t = card.cols ? `${i % card.cols.length ? "" : `<b>${tx(r.label)}</b><br>`}${tx(card.cols[i % card.cols.length])}` : tx(r.label);
      const n = el("input", "num"); n.inputMode = "text"; n.autocomplete = "off"; n.addEventListener("input", ready);
      n.addEventListener("keydown", (e) => { if (e.key === "Enter" && !go.disabled) go.click(); });
      l.append(el("span", "", t), n); work.append(l); return n;
    });
    given = () => ins.map(val);
    const val = (n) => parseInt(n.value.replace(/[−–]/g, "-").trim(), 10);
    read = () => ins.every((n) => !Number.isNaN(val(n))) && { ok: ins.every((n, i) => val(n) === card.rows[i].key) };
    mark = (res) => ins.forEach((n, i) => { const ok = val(n) === card.rows[i].key; n.classList.add(ok ? "key" : "miss"); if (!ok) n.after(el("span", "true", tx(`$${card.rows[i].key}$`))); });
  }
  if (card.form === "blanks") {
    const p = el("p", "blanks"), sel = [];
    card.text.split(/\{\{(\d+)\}\}/).forEach((t, i) => {
      if (i % 2 === 0) return p.append(el("span", "", tx(t)));
      const s = el("select"); s.setAttribute("aria-label", "Blank " + t);
      s.append(new Option("…", ""), ...card.items[t - 1].options.map((o, j) => new Option(flat(o), j)));
      s.addEventListener("change", ready); sel.push(s); p.append(s);
    });
    work.append(p);
    read = () => sel.every((s) => s.value !== "") && { ok: sel.every((s, i) => +s.value === card.items[i].answer) };
    mark = () => sel.forEach((s, i) => { const ok = +s.value === card.items[i].answer && s.value !== ""; s.classList.add(ok ? "key" : "miss"); if (!ok) s.after(el("span", "true", tx(card.items[i].options[card.items[i].answer]))); });
  }
  if (card.form === "order") {
    const chosen = [];
    work.append(el("p", "tip", "Click the lines in their order. Click a numbered line to take it back."));
    const bs = card.items.map((t, i) => { const b = btn(t, "opt line", () => { const at = chosen.indexOf(i); at < 0 ? chosen.push(i) : chosen.splice(at, 1); draw(); }); b.prepend(el("i", "n")); work.append(b); return b; });
    const draw = () => { bs.forEach((b, i) => { const at = chosen.indexOf(i); b.firstChild.textContent = at < 0 ? "" : at + 1; b.setAttribute("aria-pressed", at >= 0); }); ready(); };
    draw(); work.classList.add("opts");
    read = () => chosen.length === bs.length && { ok: card.key.every((x, i) => chosen[i] === x) };
    mark = () => card.key.forEach((x, i) => { const b = bs[x]; b.classList.add(chosen[i] === x ? "key" : "miss"); b.firstChild.textContent = i + 1; work.append(b); });
  }
  if (card.form === "fault") {
    let at = -1;
    const ol = el("ol", "lines"), bs = card.lines.map((t, i) => { const li = el("li"), b = btn(t, "opt line", () => { at = i; bs.forEach((x, j) => x.setAttribute("aria-pressed", j === i)); ready(); }); b.setAttribute("aria-pressed", "false"); li.append(b); ol.append(li); return b; });
    work.append(ol);
    given = () => at;
    read = () => at >= 0 && { ok: at === card.key, say: at < card.key ? "That line is sound." : at > card.key ? "That line follows from the ones before it. The fault is earlier." : "" };
    mark = () => { bs[card.key].classList.add("key"); if (at >= 0 && at !== card.key) bs[at].classList.add("miss"); };
  }
  if (card.form === "make") {
    const m = MAKE[card.make](work, ready);
    read = m.read;
  }
  return box;
}

// The small bubble for a yes or no. What is pressed stays, and the right one is ringed.
function bubble(then, key) {
  const b = el("div", "bubble"); b.setAttribute("role", "group"); b.setAttribute("aria-label", "Your answer");
  const bs = YESNO.map((t, i) => btn(t, i === 2 ? "unsure" : "", () => {
    bs.forEach((x, j) => { x.setAttribute("aria-pressed", j === i); x.disabled = true; if (j === key) { x.classList.add("key"); x.setAttribute("aria-label", t === YESNO[j] ? `${YESNO[j]}, right` : `${YESNO[j]}, the answer`); } else if (j === i && i !== 2) x.classList.add("miss"); });
    then(i);
  }));
  bs.forEach((x) => { x.setAttribute("aria-pressed", "false"); b.append(x); });
  return b;
}

/* Things to make. Any answer that has the property is right; the computer tests it. */
function tilings(S) { // four translates of S that cover Z/12, or null
  const free = (used) => { for (let x = 0; x < 12; x++) if (!used.has(x)) return x; return -1; };
  const go = (used, T) => {
    if (used.size === 12) return T;
    const x = free(used);
    for (const s of S) { const t = (x - s + 12) % 12, P = S.map((y) => (y + t) % 12); if (P.every((y) => !used.has(y))) { const r = go(new Set([...used, ...P]), [...T, t]); if (r) return r; } }
    return null;
  };
  return go(new Set(), []);
}
const set = (S) => `\\lbrace ${S.join(", ")} \\rbrace`;
const isSub12 = (S) => S.includes(0) && S.every((a) => S.every((b) => S.includes((a - b + 12) % 12)));
function clock(work, onChange, start = [0]) {
  const S = new Set(start), row = el("div", "clock");
  const bs = [...Array(12).keys()].map((x) => { const b = btn(String(x), "tick", () => { S.has(x) ? S.delete(x) : S.add(x); draw(); }); row.append(b); return b; });
  const draw = () => { bs.forEach((b, x) => b.setAttribute("aria-pressed", S.has(x))); onChange([...S].sort((a, b) => a - b)); };
  work.append(row); draw(); return () => [...S].sort((a, b) => a - b);
}
function choosePerm(work, group, label, ready) {
  const l = el("label", "row"), s = el("select"); s.append(new Option("…", ""), ...G.groups[group].el.map((g, i) => new Option(G.text(g), i)));
  s.addEventListener("change", ready); l.append(el("span", "", tx(label)), s); work.append(l);
  return () => (s.value === "" ? null : G.groups[group].el[+s.value]);
}
const power = (g, n) => { let r = G.id(g.length); for (let i = 0; i < n; i++) r = G.mul(g, r); return r; };
const MAKE = {
  tile(work, ready) {
    let get; get = clock(work, () => get && ready());
    return { read() {
      const S = get(); if (S.length !== 3) return null;
      if (!S.includes(0)) return { ok: false, say: "Your set has to contain $0$." };
      if (isSub12(S)) return { ok: false, say: `$${set(S)}$ tiles, but it is a subgroup.` };
      const T = tilings(S);
      return T ? { ok: true, say: `Move $${set(S)}$ by $${T.sort((a, b) => a - b).join(", ")}$.` } : { ok: false, say: `No four translates of $${set(S)}$ cover the group: all choices have been tried.` };
    } };
  },
  notile(work, ready) {
    let get; get = clock(work, () => get && ready());
    return { read() {
      const S = get(); if (S.length !== 3) return null;
      if (!S.includes(0)) return { ok: false, say: "Your set has to contain $0$." };
      const T = tilings(S);
      return T ? { ok: false, say: `This one tiles: move it by $${T.sort((a, b) => a - b).join(", ")}$.` } : { ok: true, say: "All choices have been tried, and none works." };
    } };
  },
  cube(work, ready) {
    const subs = G.subgroups("S3").filter((H) => H.length < 6 && H.length > 1), l = el("label", "row"), s = el("select");
    s.append(new Option("…", ""), ...subs.map((H, i) => new Option("{" + H.map(G.text).join(", ") + "}", i))); s.addEventListener("change", ready);
    l.append(el("span", "", tx("$H$")), s); work.append(l);
    const g = choosePerm(work, "S3", "$g$", ready);
    return { read() {
      const x = g(); if (!x || s.value === "") return null;
      const H = subs[+s.value], c = power(x, 3);
      if (H.length !== 2) return { ok: false, say: "This subgroup has index $2$." };
      return G.has(H, c) ? { ok: false, say: `$g^3 = ${G.tex(c)}$, and this is in $H$.` } : { ok: true, say: `$g^3 = ${G.tex(c)}$, and this is not in $H$.` };
    } };
  },
  power6(work, ready) {
    const g = choosePerm(work, "S4", "$g$", ready);
    return { read() { const x = g(); if (!x) return null; const c = power(x, 6); return G.same(c, G.id(4)) ? { ok: false, say: "Here $g^6 = e$." } : { ok: true, say: `$g^6 = ${G.tex(c)}$.` }; } };
  },
};

/* A pile: one exercise at a time, the next one behind it. A circle is full when the exercise was
   right without help, half when it needed help or missed. When the pile is done it closes to a line. */
function pile(name) {
  const p = DRILLS.piles[name], need = p.show, st = (mem.piles[name] = mem.piles[name] || { r: [] }), box = el("section", "pile");
  const head = el("header"), dots = el("span", "dots"), slot = el("div", "slot"), foot = el("div", "next");
  head.append(el("span", "about", tx(p.title)), dots); box.append(head, slot, foot);
  const first = p.items.filter((x) => !x.family), more = p.items.filter((x) => x.family);
  const card = (n) => drill(n < first.length ? first[n] : more.length ? more[(n - first.length) % more.length] : first[n % first.length]);
  const circles = () => {
    const n = Math.max(need, st.r.length);
    dots.innerHTML = [...Array(Math.min(n, 12)).keys()].map((i) => `<i class="${st.r[i] ? (st.r[i] === "right" ? "full" : "half") : ""}"></i>`).join("");
    dots.setAttribute("role", "img");
    dots.setAttribute("aria-label", `${st.r.length} of ${need} done, ${st.r.filter((x) => x === "right").length} without help`);
    box.classList.toggle("last", !more.length && st.r.length >= need - 1);
  };
  const shut = () => {
    slot.innerHTML = ""; foot.innerHTML = ""; box.classList.add("shut");
    foot.append(btn(more.length ? "Another one" : "Look again", "link", () => { box.classList.remove("shut"); deal(more.length ? st.r.length : 0, !more.length); }));
  };
  const deal = (n, again) => {
    foot.innerHTML = ""; slot.innerHTML = "";
    slot.append(exercise(card(n), (res) => {
      if (!again) { st.r.push(res); st.last = Date.now(); save(); circles(); }
      const done = again ? n + 1 >= first.length : st.r.length >= need;
      if (!done || more.length) foot.append(btn(done ? "Another one" : "Next", done ? "link" : "go", () => { deal(n + 1, again); slot.querySelector(".q").scrollIntoView({ block: "nearest" }); }));
      if (done) foot.append(btn("Close", "go", shut));
    }));
  };
  circles();
  st.r.length >= need ? shut() : deal(st.r.length);
  return box;
}

/* The one place to write. A stand-in for the shared input of the site: it takes and gives
   { source, hand } under an id that never changes, and nothing here depends on how it looks. */
const KEYS = [["∈", "\\in"], ["∉", "\\notin"], ["⊆", "\\subseteq"], ["≤", "\\le"], ["∩", "\\cap"], ["→", "\\to"], ["↦", "\\mapsto"], ["π", "\\pi"], ["⁻¹", "^{-1}"], ["·", "\\cdot"], ["≠", "\\ne"], ["∼", "\\sim"], ["ℤ", "\\mathbb{Z}"], ["$…$", null]];
function input({ id, size, title, onChange }) {
  const box = el("div", "input " + size), val = mem.answers[id] || { source: "", hand: null };
  const area = el("textarea"), shown = el("div", "shown"), keys = el("div", "keys"), pad = el("canvas", "pad"), mode = el("div", "mode");
  area.setAttribute("aria-label", title || "Your answer"); area.value = val.source; area.placeholder = "Write here. Mathematics goes between dollar signs."; area.rows = { line: 1, short: 3, proof: 7 }[size];
  const put = () => { mem.answers[id] = { source: area.value, hand: strokes.length ? strokes : null }; save(); if (onChange) onChange(mem.answers[id]); };
  const draw = () => { const m = /\$[^$]+\$|[∈∉⊆≤∩→↦π∼ℤ]/.test(area.value); shown.hidden = !m; if (m) shown.innerHTML = md(area.value); area.style.height = "auto"; if (area.scrollHeight) area.style.height = area.scrollHeight + 2 + "px"; };
  area.addEventListener("input", () => { draw(); put(); });
  KEYS.forEach(([sign, code]) => keys.append(btn(code === null ? "" : sign, "sign", () => {
    const a = area.selectionStart, b = area.selectionEnd, before = area.value.slice(0, a), inside = (before.match(/\$/g) || []).length % 2 === 1;
    const mid = code === null ? `$${area.value.slice(a, b)}$` : inside ? code + " " : `$${code}$`;
    area.value = before + mid + area.value.slice(b); const c = a + mid.length - (inside && code ? 0 : 1); area.focus(); area.setSelectionRange(c, c); draw(); put();
  })));
  keys.lastChild.textContent = "$ $"; keys.lastChild.setAttribute("aria-label", "Begin mathematics");
  const strokes = val.hand || []; let cur = null;
  const paint = () => { const w = pad.clientWidth; if (!w) return; const h = pad.clientHeight, k = devicePixelRatio || 1; pad.width = w * k; pad.height = h * k; const c = pad.getContext("2d"); c.scale(k, k); c.lineWidth = 2; c.lineCap = c.lineJoin = "round"; c.strokeStyle = "#15241B"; strokes.forEach((s) => { c.beginPath(); s.forEach(([x, y], i) => (i ? c.lineTo(x * w, y * w) : c.moveTo(x * w, y * w))); c.stroke(); }); };
  const pt = (e) => { const r = pad.getBoundingClientRect(); return [(e.clientX - r.left) / r.width, (e.clientY - r.top) / r.width]; };
  pad.addEventListener("pointerdown", (e) => { e.preventDefault(); pad.setPointerCapture(e.pointerId); strokes.push((cur = [pt(e)])); });
  pad.addEventListener("pointermove", (e) => { if (cur) { cur.push(pt(e)); paint(); } });
  ["pointerup", "pointercancel"].forEach((n) => pad.addEventListener(n, () => { if (cur) { cur = null; put(); } }));
  const rub = btn("Rub out the last stroke", "link", () => { strokes.pop(); paint(); put(); });
  const show = (hand) => { pad.hidden = rub.hidden = !hand; area.hidden = keys.hidden = hand; if (hand) { shown.hidden = true; paint(); } else draw(); t.setAttribute("aria-pressed", !hand); h.setAttribute("aria-pressed", hand); };
  const t = btn("Type", "", () => show(false)), h = btn("By hand", "", () => show(true));
  mode.append(t, h); box.append(mode, keys, area, shown, pad, rub);
  show(!val.source && strokes.length > 0); setTimeout(() => (pad.hidden ? draw() : paint()), 0);
  return box;
}

/* A question answered in words: write, take hints one by one, compare. */
function written(w, solution) {
  const box = el("section", "write"), hints = el("div", "hints"), act = el("div", "act"), out = el("div", "model"); let n = 0;
  if (w.title) box.append(el("h3", "", tx(w.title)));
  box.append(el("div", "q", md(w.q)), input({ id: w.write, size: w.size || "proof", title: w.title }), hints, act, out);
  const hs = w.hints || [], hint = btn("A hint", "link", () => {
    const h = hs[n++]; const d = el("div", "hint"); h.card ? d.append(el("p", "tip", "The lines of a proof, out of order."), exercise(h.card(), () => {})) : (d.innerHTML = md(h)); hints.append(d);
    if (n >= hs.length) hint.remove(); else hint.textContent = "Another hint";
  });
  const show = btn(solution ? "Compare with a solution" : "Compare with an answer", "go", () => {
    show.remove(); hint.remove();
    out.innerHTML = `<h4>${solution ? "A solution" : "One good answer"}</h4>${md(w.model)}`;
    if (w.points) {
      out.append(el("h4", "", "Does yours do this?")); const saved = ((mem.answers[w.write] = mem.answers[w.write] || { source: "", hand: null }).has = mem.answers[w.write].has || []);
      w.points.forEach((p, i) => { const l = el("label", "point"), c = el("input"); c.type = "checkbox"; c.checked = saved.includes(i); c.addEventListener("change", () => { const a = mem.answers[w.write]; a.has = [...out.querySelectorAll("input")].flatMap((x, j) => (x.checked ? [j] : [])); save(); }); l.append(c, el("span", "", tx(p))); out.append(l); });
    }
  });
  if (hs.length) act.append(hint);
  act.append(show);
  return box;
}
