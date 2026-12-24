{
const $ = (s, r = document) => r.querySelector(s), $$ = (s, r = document) => [...r.querySelectorAll(s)];
const M = (h) => h.replace(/\$\$([^$]+)\$\$|\$([^$]+)\$/g, (_, d, i) => (window.katex ? katex.renderToString(d || i, { displayMode: !!d, throwOnError: false }) : `<i>${d || i}</i>`));
const L = DRILLS.LINES;

/* ── What each page holds ─────────────────────────────────────────────── */
const ATOMS = {
  os: {
    short: "A formula", title: "Finite orbit–stabiliser formula", id: "grp.actions.orbit-stabiliser-finite-count",
    says: "Let a finite group $G$ act on a set $X$, and let $x\\in X$. Then $$|G|=|G\\cdot x|\\,|G_x|.$$",
    idea: "Sort the elements of $G$ into piles, by where they send $x$. There is a pile for each point of the orbit, and the piles are equally high.",
    uses: [["$G$ is finite", [4]], ["every move can be undone", [2, 3]], ["$X$ is finite", []]],
    ifs: [["$G$ is not finite", "The piles still match the cosets of $G_x$, one to one, and they are all copies of $G_x$. Only the product of sizes loses its sense.", "The integers move the line by $n\\cdot x=x+n$. The orbit of $0$ is $\\mathbb Z$, and only $n=0$ fixes it."],
      ["moves cannot be undone", "There is still one pile for each point that is reached. The piles need no longer be equal.", "The identity and two constant maps: three maps, an orbit of two, and two maps that stay. Choose “three maps” in the picture."],
      ["only a subset of $G$ is used", "The orbit of the subset still makes sense. The count is lost, because the subset has nothing with which to pass from one element of a pile to the next.", "The subset $\\{e,(1\\,2),(1\\,3),(2\\,3)\\}$ of $S_3$ sends $1$ to $1$ twice, to $2$ once and to $3$ once."]],
    near: [["Lagrange's theorem", "counts cosets of any subgroup. This counts points; the cosets of $G_x$ turn into points.", "grp.cosets.lagrange"], ["Counting orbits", "asks how many orbits there are. This asks how large one of them is.", "grp.actions.orbit-counting"], ["The bijection $G/G_x\\to G\\cdot x$", "says more: which coset goes to which point. It holds for infinite groups too.", "grp.actions.orbit-stabiliser-bijection"]],
    goal: { state: 2, recognise: 3, apply: 3, reconstruct: 1, explain: 2 },
  },
  nor: {
    short: "A definition", title: "Normal subgroup", id: "grp.cosets.normal-subgroup",
    says: "A subgroup $H$ of a group $G$ is <b>normal</b> in $G$, written $H\\trianglelefteq G$, when, for every $g\\in G$ and every $h\\in H$, $$ghg^{-1}\\in H.$$",
    idea: "One theorem that shows the definition at work: <i>a subgroup with two left cosets is normal.</i> Cut $G$ in two from the left and in two from the right. One piece is $H$ both times, so the other is the same as well.",
    uses: [["there are two cosets", [0, 1, 2, 4]], ["$H$ is a subgroup", [0, 1, 2, 3]], ["$G$ is finite", []]],
    ifs: [["“for every $g$” becomes “for some $g$”", "Nothing is left: $g=e$ does it for every subgroup.", "$\\{e,(1\\,2)\\}$ in $S_3$."],
      ["$G$ becomes a smaller group", "The condition gets weaker, since fewer $g$ are asked. “Normal” is said of a pair of groups, never of $H$ alone.", "$\\{e,(1\\,3)\\}$ is normal in $\\{e,(1\\,3),(2\\,4),(1\\,3)(2\\,4)\\}$ and not in $D_4$."],
      ["$ghg^{-1}\\in H$ becomes $ghg^{-1}=h$", "Too much is asked. This says that $H$ lies in the centre of $G$.", "$A_3$ is normal in $S_3$, and no element of it but $e$ is central."]],
    near: [["The centre", "each of its elements stays where it is under conjugation. In a normal subgroup they may change places.", "grp.cosets.centre"], ["The normaliser of $H$", "is the set of those $g$ for which $gHg^{-1}=H$. $H$ is normal when that is all of $G$.", "grp.cosets.normaliser"], ["The kernel of a homomorphism", "is the same thing met from the other side: the kernels are exactly the normal subgroups.", "grp.homs.kernel-normal"]],
    goal: { state: 2, recognise: 3, apply: 3, reconstruct: 1, explain: 1 },
  },
};
const CAPS = [["state", "Say it", "state it from memory"], ["recognise", "Tell it apart", "know when it holds and when it does not"], ["apply", "Use it", "draw what follows in a case you have not seen"], ["reconstruct", "Prove it", "put the proof together from the idea"], ["explain", "Say why", "say what each assumption is for"]];
const VIEWS = {
  text: ["In the text", "<b>You read, and each part asks you something before you go on.</b> Good for a first meeting. What you are asked to remember is covered when you begin. The risk: the page is long, and the exercises far apart."],
  bench: ["The bench", "<b>You work, and the page stands beside you.</b> It chooses the exercises, mixes them, and covers the page when you are to remember. The risk: one can practise without having read."],
  leaf: ["The leaf", "<b>You see first what it takes to master this, and go into one part.</b> Good for coming back. The risk: every sitting begins with a choice."],
  above: ["Above one page", "<b>What a single page can never train is choosing the right tool, because its title gives the tool away.</b> That is the work of readings and inquiries."],
};

/* ── What was done: dated events, never a score ───────────────────────── */
const KEY = "arche-mastery-prototype";
let log = []; try { log = JSON.parse(localStorage.getItem(KEY)) || []; } catch {}
const save = () => { try { localStorage.setItem(KEY, JSON.stringify(log.slice(-2000))); } catch {} };
const day = (t) => new Date(t).toLocaleDateString("en-GB", { day: "numeric", month: "long" });
function standing(atom, can) {
  const ev = log.filter((e) => e.atom === atom && e.can === can), last = ev.at(-1), need = ATOMS[atom]?.goal[can] || 3;
  if (!last) return { cls: "none", say: "Not tried yet" };
  // A run: different exercises, right and without help, up to the last one. One's own judgement does not count.
  const judged = ev.filter((e) => !e.own), run = new Set();
  let shown = null;
  for (const e of judged) { if (e.ok && !e.help) run.add(e.q); else { run.clear(); if (!e.ok) shown = null; } if (run.size >= need) shown = e.t; }
  if (shown) return { cls: "done", say: `Shown alone, ${day(shown)}`, again: `Asked again from ${day(shown + 3 * 864e5)}` };
  const l = judged.at(-1);
  if (!l) return { cls: "some", say: `You judged it yourself, ${day(last.t)}` };
  if (!l.ok) return { cls: "some", say: "The last one went wrong" };
  if (l.help) return { cls: "some", say: "Right, with help" };
  return { cls: "some", say: `Right ${["", "once", "twice"][run.size] || "several times"}, alone` };
}
const watchers = new Set(), tell = () => watchers.forEach((f) => f());

/* ── One drill ────────────────────────────────────────────────────────── */
let serial = 0;
function drill(box, { atom, caps, next, onNew }) {
  const set = DRILLS.sets[atom], fams = Object.keys(set).filter((f) => caps.includes(set[f].can));
  let d, fam, ans, help, done, seen = [], uid;
  const fresh = () => {
    fam = next ? next(fams, fam) : fams.length > 1 ? DRILLS.mix(fams.filter((f) => f !== fam))[0] : fams[0];
    for (let i = 0; i < 12; i++) { d = set[fam].make(); if (!seen.includes(d.q + d.opts)) break; }
    seen = [d.q + d.opts, ...seen].slice(0, 6);
    ans = ["number", "choice", "tool"].includes(d.form) ? "" : d.form === "pair" ? [-1, -1] : [];
    help = done = false; uid = "d" + ++serial;
    if (d.form === "order") do d.mixed = DRILLS.mix(L[d.lines].text.map((_, i) => i)); while (DRILLS.right(d, d.mixed));
    draw(); onNew?.(set[fam].can);
  };
  const ready = () => d.form === "recall" || (d.form === "order" ? ans.length === d.mixed.length : d.form === "pair" ? ans.every((x) => x >= 0) : d.form === "many" ? ans.length > 0 : ans !== "");
  const opt = (html, i, on, key) => `<button type="button" class="opt ${done ? (key ? "key" : on ? "wrong" : "") : ""}" data-i="${i}" aria-pressed="${on}" ${done ? "disabled" : ""}>${html}</button>`;
  const body = () => {
    if (d.form === "number" || d.form === "tool") return `<label class="quiet" for="${uid}">Your answer</label><br><input class="num" id="${uid}" inputmode="numeric" autocomplete="off" value="${ans ?? ""}" ${done ? "disabled" : ""}>${d.form === "tool" ? ` <button type="button" class="opt" style="display:inline-flex;vertical-align:top" data-none aria-pressed="${ans === null}" ${done ? "disabled" : ""}>It cannot be known from this</button>` : ""}`;
    if (d.form === "choice") return `<div class="opts short">${d.opts.map((o, i) => opt(M(o), i, ans === i, d.key === i)).join("")}</div>`;
    if (d.form === "many" && d.lines) return `<div class="opts">${L[d.lines].text.map((o, i) => opt(`<i class="n">${i + 1}</i><span>${M(o)}</span>`, i, ans.includes(i), d.key.includes(i))).join("")}${opt(d.none, -1, ans.includes(-1), !d.key.length)}</div>`;
    if (d.form === "many") return `<div class="opts ${d.wide ? "wide" : ""}">${d.opts.map((o, i) => opt(`<span>${M(o)}</span>`, i, ans.includes(i), d.key.includes(i))).join("")}</div>`;
    if (d.form === "order") return `<div class="opts">${[...ans, ...d.mixed.filter((i) => !ans.includes(i))].map((i) => opt(`<i class="n">${ans.includes(i) ? ans.indexOf(i) + 1 : "·"}</i><span>${M(L[d.lines].text[i])}</span>`, i, ans.includes(i), false).replace(" wrong", "")).join("")}</div>${done ? "" : `<p class="quiet" style="margin:10px 0 0">Tap the lines in order. Tap one again to take it back.</p>`}`;
    if (d.form === "pair") return `<div class="pairs">${[["$h$, from the subgroup", d.H], ["$g$, from the group", d.el]].map(([t, S], k) => `<p>${M(t)}</p><div class="opts wide" data-k="${k}">${S.map((x, i) => opt(M(`$${G.tex(x)}$`), i, ans[k] === i, false).replace(" wrong", "")).join("")}</div>`).join("")}</div>`;
    return d.write && !done ? `<label class="quiet" for="${uid}">Write it here, or on paper</label><textarea id="${uid}"></textarea>` : "";
  };
  const after = () => {
    if (!done) return "";
    if (d.form === "recall") return `<div class="after"><p>${M(d.why)}</p><p>Did yours have these?</p><ul>${d.key.map((k) => `<li>${M(k)}</li>`).join("")}</ul>${done === "asked" ? `<div class="act"><button type="button" class="go" data-own="1">It had them all</button><button type="button" class="go" data-own="0">Something was missing</button></div>` : ""}</div>`;
    const ok = done === "right", say = d.form === "tool" ? `The answer is ${d.key === null ? "that it cannot be known" : `$${d.key}$`}. ` : d.form === "number" && !ok ? `The answer is $${d.key}$. ` : "";
    const c = d.form === "pair" ? G.conj(d.el[ans[1]], d.H[ans[0]]) : null;
    const yours = c ? `<p>${M(`Your choice gives $ghg^{-1}=${G.tex(c)}$, which ${ok ? "is not" : "is"} in the subgroup.`)}</p>` : "";
    return `<div class="after" role="status">${yours}<p><span class="verdict ${ok ? "ok" : "miss"}">${ok ? "Right" : "Not right"}</span>${M(say + d.why)}</p>${d.facts ? `<p class="facts">What did the work here?</p><div class="opts">${d.facts.map((f, i) => `<button type="button" class="opt ${d.told !== undefined ? (i === d.tool ? "key" : i === d.told ? "wrong" : "") : ""}" data-fact="${i}" ${d.told !== undefined ? "disabled" : ""}>${f}</button>`).join("")}</div>` : ""}</div>`;
  };
  function draw() {
    const kept = $("textarea", box)?.value;
    box.className = "drill";
    box.innerHTML = `<header><span>${set[fam].name}</span></header><div class="q">${M(d.q)}</div>${body()}${help && !done ? `<p class="hint">${M(d.help)}</p>` : ""}${after()}
      <div class="act">${done && done !== "asked" ? `<button type="button" class="go" data-a="new">${Object.keys(set).length && fams.length === 1 && d.form === "order" ? "Again" : "Another"}</button>` : done ? "" : `<button type="button" class="go" data-a="check" ${ready() ? "" : "disabled"}>${d.form === "recall" ? "Compare" : "Check"}</button>${d.help && !help ? `<button type="button" class="link" data-a="help">Give me a start</button>` : ""}${d.form !== "recall" ? `<button type="button" class="link" data-a="give">Show me this one</button>` : ""}`}</div>`;
    if (kept && $("textarea", box)) $("textarea", box).value = kept;
  }
  const end = (ok, own) => { log.push({ atom, can: set[fam].can, f: fam, q: d.q + (d.opts || ""), ok, own, help: help || box.dataset.peek === "1", t: Date.now() }); save(); tell(); };
  box.oninput = (e) => { if (e.target.matches(".num")) { ans = e.target.value.trim().replace(/[^\d]/g, ""); $("[data-a=check]", box).disabled = !ready(); $("[data-none]", box)?.setAttribute("aria-pressed", "false"); } };
  box.onkeydown = (e) => { if (e.key === "Enter" && e.target.matches(".num") && ready()) $("[data-a=check]", box).click(); };
  box.onclick = (e) => {
    const b = e.target.closest("button"); if (!b) return;
    if (b.dataset.a === "new") { fresh(); $("button.opt,input", box)?.focus({ preventScroll: true }); return; }
    if (b.dataset.a === "help") help = true;
    else if (b.dataset.a === "give") { help = true; done = "wrong"; end(false); }
    else if (b.dataset.a === "check") { if (d.form === "recall") done = "asked"; else { const ok = DRILLS.right(d, ans.includes?.(-1) ? [] : ans); done = ok ? "right" : "wrong"; end(ok); } }
    else if (b.dataset.own) { done = "told"; end(b.dataset.own === "1", true); }
    else if (b.dataset.fact) d.told = +b.dataset.fact;
    else if ("none" in b.dataset) ans = ans === null ? "" : null;
    else if (b.dataset.i !== undefined) {
      const i = +b.dataset.i;
      if (d.form === "choice") ans = i;
      else if (d.form === "pair") ans[+b.parentNode.dataset.k] = i;
      else if (d.form === "order") ans = ans.includes(i) ? ans.filter((x) => x !== i) : [...ans, i];
      else ans = ans.includes(i) ? ans.filter((x) => x !== i) : d.lines && (i < 0 || ans.includes(-1)) ? [i] : [...ans, i];
    } else return;
    const at = b.dataset.i, k = b.parentNode.dataset.k; draw();
    const again = at !== undefined && $(`${k ? `[data-k="${k}"] ` : ""}[data-i="${at}"]`, box);
    (again || $(done ? ".act .go" : "[data-a=check]", box))?.focus({ preventScroll: true });
  };
  fresh();
  return { fresh, fam: () => fam };
}

/* ── The features ─────────────────────────────────────────────────────── */
const subsets = G.id(4).flatMap((a) => G.id(4).filter((b) => b > a).map((b) => [a, b]));
const ACTIONS = [
  { say: "square", of: "The eight symmetries of a square, on its corners", el: G.groups.D4.el, pts: ["1", "2", "3", "4"], go: (g, i) => g[i] },
  { say: "four points", of: "The even permutations of four points", el: G.groups.A4.el, pts: ["1", "2", "3", "4"], go: (g, i) => g[i] },
  { say: "pairs of four", of: "All permutations of four points, on the six pairs", el: G.groups.S4.el, pts: subsets.map((s) => `{${s.map((x) => x + 1).join(",")}}`), go: (g, i) => subsets.findIndex((s) => s.every((x) => subsets[i].map((y) => g[y]).includes(x))) },
  { say: "one left alone", of: "The permutations of 1, 2, 3, with a fourth point left alone", el: G.groups.S3.el.map((g) => [...g, 3]), pts: ["1", "2", "3", "4"], go: (g, i) => g[i] },
  { say: "three maps", of: "The identity and two constant maps on three points, not a group", el: [[0, 1, 2], [1, 1, 1], [2, 2, 2]], names: ["id", "to q", "to r"], pts: ["p", "q", "r"], go: (g, i) => g[i], start: 1 },
];
function piles(box) {
  let a = ACTIONS[0], x = 0, h = null;
  const draw = () => {
    const at = a.pts.map((_, i) => a.el.filter((g) => a.go(g, x) === i)), fix = at[x], orbit = at.filter((p) => p.length).length, group = !a.names;
    const name = (g) => (a.names ? a.names[a.el.indexOf(g)] : G.text(g));
    const pile = h && a.go(h, x);
    const label = (g, i) => (h && i === pile && i !== x ? `${G.text(h)} ∘ ${G.text(G.mul(G.inv(h), g))}` : name(g));
    box.innerHTML = `<div class="pick" role="group" aria-label="What acts">${ACTIONS.map((b, i) => `<button type="button" data-act="${i}" aria-pressed="${a === b}">${b.say}</button>`).join("")}</div>
      <p class="quiet">${a.of}. Each leaf is one element, and stands over the point to which it carries <b>${a.pts[x]}</b>.</p>
      <div class="piles">${at.map((p, i) => `<div class="pile ${i === x ? "home" : ""} ${p.length ? "" : "out"}">${p.map((g) => `<button type="button" class="chip ${g === h ? "from" : ""}" data-g="${a.el.indexOf(g)}">${label(g, i)}</button>`).join("")}<button type="button" class="pt" data-x="${i}" aria-pressed="${i === x}">${a.pts[i]}<small>${i === x ? "start" : p.length ? "&nbsp;" : "not reached"}</small></button></div>`).join("")}</div>
      <p class="cap"><span class="big">${M(group ? `$${a.el.length}=${orbit}\\times${fix.length}$` : a.el.length === orbit * fix.length ? `$${a.el.length}=${orbit}\\times${fix.length}$` : `$${a.el.length}\\neq${orbit}\\times${fix.length}$`)}</span> &nbsp;${h && pile !== x ? `Everything in this pile is ${G.text(h)} after something that stays at ${a.pts[x]}.` : group ? `${a.el.length} elements, ${orbit} ${orbit === 1 ? "place" : "places"}, ${fix.length} for each. The dark pile is the stabiliser of ${a.pts[x]}.` : "Constant maps cannot be undone, and here the piles need not agree."}</p>
      <p class="quiet">Tap a point to start from it${group ? ", or a pale leaf to see its pile as a copy of the dark one" : ""}.</p>`;
  };
  box.onclick = (e) => {
    const b = e.target.closest("button"); if (!b) return;
    if (b.dataset.act) { a = ACTIONS[+b.dataset.act]; x = a.start || 0; h = null; }
    else if (b.dataset.x) { x = +b.dataset.x; h = null; }
    else if (b.dataset.g && !a.names) { const g = a.el[+b.dataset.g]; h = h === g ? null : g; }
    draw();
  };
  draw();
}
function sides(box) {
  let name = "D4", k = 1;
  const draw = () => {
    const gr = G.groups[name], subs = G.subgroups(name).filter((H) => H.length > 1 && H.length < gr.el.length), H = subs[k % subs.length];
    const R = G.cosets(gr.el, H, G.right), Lf = G.cosets(gr.el, H), col = (x) => R.findIndex((c) => G.has(c, x)), n = G.isNormal(gr.el, H);
    const seen = new Set(); let g = null; for (const c of Lf) if (new Set(c.map(col)).size > 1 && !g) g = c[0];
    box.innerHTML = `<div class="pick" role="group" aria-label="Group">${["S3", "D4", "A4", "S4"].map((s) => `<button type="button" data-gr="${s}" aria-pressed="${s === name}">${M(`$${G.groups[s].tex}$`)}</button>`).join("")}<label class="quiet" for="${box.id}-h">Subgroup</label><select id="${box.id}-h">${subs.map((S, i) => `<option value="${i}" ${S === H ? "selected" : ""}>${S.length} elements: ${S.map(G.text).slice(0, 5).join(", ")}${S.length > 5 ? " …" : ""}</option>`).join("")}</select></div>
      <p class="quiet">Every row is a left coset ${M("$gH$")}, the top one ${M("$H$")} itself. Elements of one colour, with one letter, are a right coset ${M("$Hg$")}.</p>
      <div class="grid">${Lf.map((c) => `<div class="row">${c.map((x) => `<span class="chip c${col(x)}">${G.text(x)} <small>${"abcdefghijkl"[col(x)]}</small></span>`).join("")}</div>`).join("")}</div>
      <p class="cap">${n ? "<b>Normal.</b> Each row has one colour: left and right cut the group into the same pieces." : `<b>Not normal.</b> Some rows mix colours. For ${M(`$g=${G.tex(g)}$`)}, ${M("$gH$")} and ${M("$Hg$")} are different sets.`}</p>`;
  };
  box.onclick = (e) => { const b = e.target.closest("[data-gr]"); if (b) { name = b.dataset.gr; k = 0; draw(); } };
  box.onchange = (e) => { k = +e.target.value; draw(); };
  draw();
}
function proof(box, atom) {
  const a = ATOMS[atom]; let on = -1;
  const draw = () => {
    const lit = on >= 0 ? a.uses[on][1] : [];
    box.innerHTML = `<p>${M(a.idea)}</p><ol class="proof ${on >= 0 ? "dim" : ""}">${L[atom].text.map((t, i) => `<li class="${lit.includes(i) ? "lit" : ""}">${M(t)}</li>`).join("")}</ol>
      <div class="pick" style="margin:16px 0 0"><span class="quiet">Where is it used that</span>${a.uses.map(([u], i) => `<button type="button" data-u="${i}" aria-pressed="${on === i}">${M(u)}</button>`).join("")}</div>${on >= 0 && !lit.length ? `<p class="cap">Nowhere.</p>` : ""}`;
  };
  box.onclick = (e) => { const b = e.target.closest("[data-u]"); if (b) { on = on === +b.dataset.u ? -1 : +b.dataset.u; draw(); } };
  draw();
}
const whatif = (box, atom) => (box.innerHTML = `<div class="ifs"><dl>${ATOMS[atom].ifs.map(([c, l, e]) => `<dt>${M(`If ${c}`)}</dt><dd>${M(l)} <span class="quiet">${M(e)}</span></dd>`).join("")}</dl></div>`);
const near = (box, atom) => (box.innerHTML = `<ul class="near">${ATOMS[atom].near.map(([t, w, id]) => `<li><a href="https://www.arche.academy/atom/${id}">${M(t)}</a> ${M(w)}</li>`).join("")}</ul>`);
const picture = (box, atom) => (atom === "os" ? piles : sides)(box);
const FEATURES = { picture: ["The picture", picture], proof: ["The proof", proof], ifs: ["Without a word", whatif], near: ["Its neighbours", near] };

/* ── The four views ───────────────────────────────────────────────────── */
const main = $("#main");
const head = (a) => `<h1>${a.title}</h1><div class="says">${M(a.says)}</div>`;

function text(atom) {
  const a = ATOMS[atom], nor = atom === "nor";
  const parts = [
    ["it", nor ? "What it says" : "What it counts", "picture", ["state"]],
    ["proof", nor ? "A proof that uses it" : "Why it is true", "proof", ["reconstruct"]],
    ["words", nor ? "What each word is for" : "What each assumption is for", "ifs", ["explain"]],
    ["near", "What it is mistaken for", "near", ["recognise"]],
    ["use", "Using it", null, ["apply"]],
  ];
  main.innerHTML = `<div class="folio"><nav class="stem" aria-label="On this page"></nav><article>${head(a)}${parts.map(([id, t, f], i) => `<section class="part" id="part-${id}"><h2>${t}</h2>${f ? `<div class="pic" id="f-${id}"></div>` : `<p style="margin-top:14px">Here the numbers change every time. Stay as long as it teaches you something.</p>`}<div id="drill-${id}"></div></section>`).join("")}<p class="quiet part"><a href="https://www.arche.academy/atom/${a.id}">Everything the library has on this</a>, with its other proofs, examples and written exercises.</p></article></div>`;
  for (const [id, , f, caps] of parts) {
    if (f) FEATURES[f][1]($(`#f-${id}`), atom);
    // To remember is not to copy: from the first touch until the answer, what it asks for is covered.
    const box = $(`#drill-${id}`), src = { it: $(".says"), proof: $("#f-proof") }[id], cover = (on) => { src.classList.toggle("covered-up", on); src.inert = on; };
    if (src) { box.addEventListener("pointerdown", (e) => { const b = e.target.closest("button"); if (b && b.dataset.a !== "new" && !$(".after", box)) cover(true); }); box.addEventListener("click", () => setTimeout(() => { if ($(".after", box)) cover(false); })); }
    drill(box, { atom, caps });
  }
  const stem = () => ($(".stem").innerHTML = parts.map(([id, t, , [c]]) => { const s = standing(atom, c); return `<a class="${s.cls}" href="#part-${id}">${t}<small>${s.say}</small></a>`; }).join(""));
  stem(); watchers.add(stem);
  $(".stem").onclick = (e) => { const l = e.target.closest("a"); if (l) { e.preventDefault(); $(l.getAttribute("href")).scrollIntoView({ behavior: matchMedia("(prefers-reduced-motion:reduce)").matches ? "auto" : "smooth" }); } };
}

function bench(atom) {
  const a = ATOMS[atom]; let only = null, tab = "picture", hidden = false;
  main.innerHTML = `<div class="bench"><section class="book"></section><section class="work"><div id="stream"></div><h3 style="margin-top:34px">What you have shown</h3><p class="quiet" style="margin:4px 0 0">Choose one to stay with it.</p><ul class="shown"></ul></section></div>`;
  const stream = $("#stream"), book = $(".book");
  const page = () => {
    book.innerHTML = hidden ? `<h1>${a.title}</h1><div class="covered"><p>The page is covered while you remember.</p><button type="button" class="link" data-peek>Look at it anyway</button></div>`
      : `${head(a)}<div class="tabs" role="tablist">${Object.entries(FEATURES).map(([k, [t]]) => `<button type="button" role="tab" aria-selected="${k === tab}" data-tab="${k}">${t}</button>`).join("")}</div><div class="pic" id="f-bench"></div>`;
    if (!hidden) FEATURES[tab][1]($("#f-bench"), atom);
  };
  book.addEventListener("click", (e) => { const t = e.target.closest("[data-tab]"); if (t) { tab = t.dataset.tab; page(); $(`[data-tab=${tab}]`).focus(); } if (e.target.closest("[data-peek]")) { hidden = false; stream.dataset.peek = "1"; page(); } });
  // First what has not been tried, then what is not yet shown, and never the same family twice running.
  const next = (fams, was) => {
    const set = DRILLS.sets[atom], rank = { none: 0, some: 1, done: 2 };
    const can = fams.filter((f) => !only || set[f].can === only), other = can.filter((f) => f !== was), from = other.length ? other : can;
    const w = (f) => rank[standing(atom, set[f].can).cls] * 2 + (was && set[f].can === set[was].can ? 1 : 0) + Math.random();
    return [...from].sort((x, y) => w(x) - w(y))[0];
  };
  const d = drill(stream, { atom, caps: CAPS.map((c) => c[0]), next, onNew: (can) => { stream.dataset.peek = "0"; const was = hidden; hidden = can === "state" || can === "reconstruct"; if (was !== hidden || !book.innerHTML) page(); } });
  // Once the answer is given there is nothing left to hide.
  const list = () => { $(".shown").innerHTML = CAPS.map(([c, t]) => { const s = standing(atom, c); return `<li><button type="button" class="${s.cls}" data-can="${c}" aria-pressed="${only === c}"><i class="leaflet"></i><b>${t}</b><span>${s.say}</span></button></li>`; }).join(""); };
  list(); watchers.add(() => { list(); if (hidden) { hidden = false; page(); } });
  $(".shown").onclick = (e) => { const b = e.target.closest("[data-can]"); if (b) { only = only === b.dataset.can ? null : b.dataset.can; d.fresh(); list(); } };
}

function leaf(atom) {
  const a = ATOMS[atom];
  // Five parts of one leaf: two pairs along the midrib, and the tip.
  const blades = {
    apply: ["M500 262C416 196 416 92 500 10C584 92 584 196 500 262Z", 50, 28],
    recognise: ["M492 330C376 350 232 300 160 160C310 116 456 190 492 330Z", 33, 48.5],
    explain: ["M508 330C624 350 768 300 840 160C690 116 544 190 508 330Z", 67, 48.5],
    state: ["M494 440C388 470 216 452 98 344C240 296 420 322 494 440Z", 30.5, 81],
    reconstruct: ["M506 440C612 470 784 452 902 344C760 296 580 322 506 440Z", 69.5, 81],
  };
  const all = () => {
    main.innerHTML = `<div class="leafpage">${head(a)}<div class="leafmap"><svg viewBox="0 0 1000 480" aria-hidden="true"><path d="M500 480C498 410 501 330 500 250" fill="none" stroke="#6B8A5E" stroke-width="3"/>${CAPS.map(([c]) => `<path class="blade ${standing(atom, c).cls}" data-can="${c}" d="${blades[c][0]}"/>`).join("")}</svg>${CAPS.map(([c, t, w]) => { const s = standing(atom, c), [, x, y] = blades[c]; return `<button type="button" class="lab ${s.cls === "done" ? "dark" : ""}" data-can="${c}" style="left:${x}%;top:${y}%;${c === "apply" ? "width:11.5%" : ""}"><b>${t}</b><span>${s.say}</span></button>`; }).join("")}</div>
      <p class="quiet" style="text-align:center;margin-top:18px">Pale is untried, green is begun, dark is shown alone. To master it is to ${CAPS.map((c) => c[2]).join("; ")}.</p></div>`;
  };
  const room = (c) => {
    const [, t, w] = CAPS.find((x) => x[0] === c), f = { state: null, recognise: "near", apply: "picture", reconstruct: null, explain: "ifs" }[c];
    main.innerHTML = `<div class="leafpage"><div class="room"><button type="button" class="back">← ${a.title}</button><h1>${t}</h1><p class="quiet" style="margin-top:8px">To ${w}.</p><div id="stream"></div>${f ? `<h3 style="margin-top:44px">${FEATURES[f][0]}</h3><div class="pic" id="f-room"></div>` : `<details><summary class="link" style="cursor:pointer">${c === "state" ? "Read the page" : "Read the proof"}</summary><div class="pic" id="f-room"></div></details>`}</div></div>`;
    drill($("#stream"), { atom, caps: [c] });
    if (f) FEATURES[f][1]($("#f-room"), atom); else if (c === "state") $("#f-room").innerHTML = M(a.says); else proof($("#f-room"), atom);
    if (!f) $("details").ontoggle = () => ($("#stream").dataset.peek = "1");
    scrollTo(0, 0);
  };
  main.onclick = (e) => { const b = e.target.closest(".leafmap [data-can]"); if (b) room(b.dataset.can); else if (e.target.closest(".back")) { all(); scrollTo(0, 0); } };
  all();
}

function above() {
  main.innerHTML = `<div class="above"><h1>What each level should leave you able to do</h1><div class="lev">
    <div><h2>One page</h2><p style="margin-top:8px">Know one thing thoroughly: say it, tell it apart, use it, prove it, say why. The page names its subject, so every exercise on it does too.</p></div>
    <div><h2>A reading</h2><p style="margin-top:8px">Follow one question to its answer, and then <b>choose</b>. Its exercises draw on several pages and do not say which. You answer first and name the fact afterwards.</p></div>
    <div><h2>An inquiry</h2><p style="margin-top:8px">See the one idea in things that look different, and see where it stops. Its exercises set side by side what separate readings have shown.</p></div></div>
    <div class="two"><section><h3>After a reading: which fact does it need?</h3><div id="d1"></div></section><section><h3>Across the inquiry “Uniform fibres”</h3><div id="d2"></div></section></div></div>`;
  drill($("#d1"), { atom: "above", caps: ["select"] }); drill($("#d2"), { atom: "above", caps: ["connect"] });
}

/* ── Which view ───────────────────────────────────────────────────────── */
let view = "text", atom = "os";
function show() {
  watchers.clear(); main.onclick = null;
  $("#views").innerHTML = Object.entries(VIEWS).map(([k, [t]]) => `<button type="button" data-v="${k}" ${k === view ? "aria-current=true" : ""}>${t}</button>`).join("");
  $("#atoms").innerHTML = view === "above" ? "" : Object.entries(ATOMS).map(([k, a]) => `<button type="button" data-at="${k}" ${k === atom ? "aria-current=true" : ""}>${a.short}</button>`).join("");
  $("#bet").innerHTML = VIEWS[view][1];
  ({ text, bench, leaf, above })[view](atom);
}
const read = () => { const [v, a] = location.hash.slice(1).split("-"); if (!VIEWS[v]) return false; view = v; atom = ATOMS[a] ? a : atom; return true; };
const go = () => { const h = view === "above" ? "#above" : `#${view}-${atom}`; if (location.hash !== h) history.replaceState(null, "", h); show(); scrollTo(0, 0); };
$("#views").onclick = (e) => { const b = e.target.closest("[data-v]"); if (b) { view = b.dataset.v; go(); } };
$("#atoms").onclick = (e) => { const b = e.target.closest("[data-at]"); if (b) { atom = b.dataset.at; go(); } };
$("#clear").onclick = () => { log = []; save(); show(); };
addEventListener("hashchange", () => read() && show());
read(); show();
}
