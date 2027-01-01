// The bar that the desk lays over every page of the site: where the text stands, comments on any part of it, a verdict,
// and the next one. It lives outside <body>, in a shadow root, so that neither the page nor the bar disturbs the other.
(() => {
  if (window.top !== window || customElements.get("arche-desk")) return;
  const MADE = document.currentScript.dataset.made; // which site this page came from
  const CSS = `
    :host { all: initial; position: fixed; inset: 0; z-index: 2147483000; pointer-events: none; font: 400 16px/1.45 DeskSerif, Georgia, serif; color: #15241B; -webkit-font-smoothing: antialiased; }
    * { box-sizing: border-box; margin: 0; }
    button, textarea { font: inherit; color: inherit; }
    button { cursor: pointer; background: none; border: 0; padding: 0; }
    a { color: inherit; }
    .bar, .panel, .chip, .said, .pin, .cover { pointer-events: auto; }
    :focus-visible { outline: 2px solid #DB8A2A; outline-offset: 2px; border-radius: 6px; }
    .bar { position: absolute; left: 50%; bottom: 18px; transform: translateX(-50%); display: flex; align-items: center; gap: 4px; max-width: calc(100vw - 24px); overflow-x: auto; scrollbar-width: none; padding: 6px; border-radius: 999px; background: #1B3A2B; color: #FAFCF7; box-shadow: 0 18px 44px -16px rgba(21,36,27,.6), 0 0 0 1px rgba(250,252,247,.08); }
    .bar > * { flex: none; }
    .home { width: 38px; height: 38px; border-radius: 50%; display: grid; place-items: center; }
    .home:hover, .icon:hover:not(:disabled), .word:hover:not(:disabled) { background: rgba(250,252,247,.12); }
    .what { flex: 0 1 auto; min-width: 0; padding: 0 12px 0 6px; max-width: 300px; line-height: 1.22; }
    .what b { display: block; font-weight: 400; font-style: italic; white-space: nowrap; overflow: hidden; text-overflow: ellipsis; }
    .what span { display: block; font-size: 13px; color: #B9CBAC; white-space: nowrap; overflow: hidden; text-overflow: ellipsis; }
    .word { height: 38px; padding: 0 15px 2px; border-radius: 999px; white-space: nowrap; }
    .word i { font-style: normal; color: #EDB262; margin-left: 4px; }
    .icon { width: 38px; height: 38px; border-radius: 50%; font-size: 19px; }
    .main { background: #DDE7CD; color: #1B3A2B; }
    .main:hover:not(:disabled) { background: #FAFCF7 !important; }
    .back { background: #DB8A2A; color: #15241B; }
    .back:hover { background: #EDA44A !important; }
    button:disabled { opacity: .38; cursor: not-allowed; }
    .line { width: 1px; height: 22px; background: rgba(250,252,247,.18); margin: 0 4px; }
    .panel { position: absolute; right: 18px; bottom: 82px; width: min(390px, calc(100vw - 36px)); max-height: min(72vh, 720px); overflow: auto; overscroll-behavior: contain; padding: 22px 24px 24px; border-radius: 22px; background: #FAFCF7; box-shadow: 0 30px 80px -24px rgba(21,36,27,.5), 0 0 0 1px rgba(33,51,40,.1); }
    .panel h2 { font: italic 400 24px/1.2 DeskSerif, Georgia, serif; letter-spacing: -.018em; }
    .panel header { display: flex; justify-content: space-between; align-items: baseline; margin-bottom: 14px; }
    .quiet { color: #4A6253; }
    .small { font-size: 14px; color: #4A6253; }
    .plain { text-decoration: underline; text-decoration-color: rgba(33,51,40,.25); text-underline-offset: 3px; color: #4A6253; font-size: 15px; }
    .plain:hover { color: #15241B; }
    .one { padding: 14px 0; border-top: 1px solid rgba(33,51,40,.1); }
    .last { padding-top: 14px; border-top: 1px solid rgba(33,51,40,.1); }
    .spot { display: block; width: 100%; text-align: left; font-size: 14px; line-height: 1.4; color: #4A6253; padding-left: 11px; border-left: 2px solid #DB8A2A; margin-bottom: 8px; overflow-wrap: anywhere; }
    .one--done .spot { border-color: #80A26B; }
    .spot:hover { color: #15241B; }
    .words { white-space: pre-wrap; overflow-wrap: anywhere; }
    .reply { margin-top: 10px; padding: 10px 14px 11px; border-radius: 12px; background: #DDE7CD; white-space: pre-wrap; }
    .acts { display: flex; gap: 16px; margin-top: 8px; align-items: center; }
    textarea { display: block; width: 100%; min-height: 96px; padding: 11px 15px; border: 1px solid rgba(33,51,40,.22); border-radius: 14px; background: #fff; resize: vertical; line-height: 1.5; field-sizing: content; }
    textarea:focus { outline: none; border-color: #4A6B3F; box-shadow: 0 0 0 3px #DDE7CD; }
    .go { padding: 7px 18px 8px; border-radius: 999px; background: #1B3A2B; color: #FAFCF7; }
    .go:hover:not(:disabled) { background: #4A6B3F; }
    .change { padding: 11px 15px; background: #fff; border: 1px solid rgba(33,51,40,.08); border-radius: 12px; margin-top: 9px; overflow-wrap: anywhere; }
    .why { margin-bottom: 12px; }
    .look { margin-bottom: 14px; padding-bottom: 6px; border-bottom: 1px solid rgba(33,51,40,.1); }
    .look h3 { font: 400 17px/1.4 DeskSerif, Georgia, serif; }
    .look > div { margin: 10px 0 14px; }
    .check { display: grid; grid-template-columns: 26px 1fr; gap: 12px; padding: 11px 0; }
    .check + .check { border-top: 1px solid rgba(33,51,40,.1); }
    .check b { width: 26px; height: 26px; border-radius: 50%; display: grid; place-items: center; font-weight: 400; background: #DDE7CD; }
    .check--open b { background: #DB8A2A; }
    .check--none b { background: none; border: 1px solid rgba(33,51,40,.3); }
    .check h3, .sub { font: 400 17px/1.4 DeskSerif, Georgia, serif; }
    .sub { margin-top: 16px; padding-top: 14px; border-top: 1px solid rgba(33,51,40,.1); }
    .panel--warn { border-top: 5px solid #DB8A2A; }
    .panel--warn ul { padding-left: 20px; margin-bottom: 12px; }
    .panel--warn li { margin-bottom: 6px; }
    ins { text-decoration: none; background: #DDE7CD; border-radius: 3px; padding: 1px 2px; }
    del { color: #8B3A2A; background: #F2DED5; border-radius: 3px; padding: 1px 2px; }
    .chip { position: absolute; padding: 6px 15px 8px; border-radius: 999px; background: #1B3A2B; color: #FAFCF7; box-shadow: 0 10px 26px -10px rgba(21,36,27,.6); transform: translateX(-50%); white-space: nowrap; }
    .cover { position: absolute; inset: 0; cursor: crosshair; }
    .ring { position: absolute; border: 2px solid #DB8A2A; border-radius: 10px; background: rgba(219,138,42,.08); pointer-events: none; transition: all .12s; }
    .ring span { position: absolute; left: -2px; bottom: 100%; margin-bottom: 4px; padding: 1px 10px 3px; border-radius: 999px; background: #DB8A2A; font-size: 14px; white-space: nowrap; }
    .hint { position: absolute; top: 18px; left: 50%; transform: translateX(-50%); padding: 8px 20px 10px; border-radius: 999px; background: #1B3A2B; color: #FAFCF7; white-space: nowrap; }
    .pin { position: absolute; width: 26px; height: 26px; border-radius: 50% 50% 50% 4px; background: #DB8A2A; color: #15241B; font-size: 14px; line-height: 24px; text-align: center; box-shadow: 0 4px 12px -4px rgba(21,36,27,.6); }
    .pin--done { background: #80A26B; }
    .said { position: absolute; bottom: 82px; left: 50%; transform: translateX(-50%); padding: 9px 20px 11px; border-radius: 999px; background: #FAFCF7; box-shadow: 0 14px 40px -14px rgba(21,36,27,.5), 0 0 0 1px rgba(33,51,40,.1); white-space: nowrap; max-width: calc(100vw - 24px); overflow: hidden; text-overflow: ellipsis; }
    .said button { margin-left: 14px; text-decoration: underline; text-underline-offset: 3px; }
    @media (max-width: 760px) { .what { display: none; } .word { padding: 0 11px 2px; } .panel { right: 12px; bottom: 76px; width: calc(100vw - 24px); } .long { display: none; } }
    @media print { :host { display: none; } }`;
  const MARK = '<svg viewBox="-3 -4.4 7 7" width="25" height="25" aria-hidden="true"><path d="M-0.5 2.2L-0.5 1A0.5 0.5 0 0 0 -1 0.5A1.5 1.5 0 0 1 -2.5 -1A3 3 0 0 1 3.5 -1A2.5 2.5 0 0 1 1 1.5A0.5 0.5 0 0 1 0.5 1A0.5 0.5 0 0 1 1 0.5A1.5 1.5 0 0 0 2.5 -1A2 2 0 0 0 -1.5 -1A0.5 0.5 0 0 0 -1 -0.5A0.5 0.5 0 0 0 -0.5 -1A1 1 0 0 1 1.5 -1A0.5 0.5 0 0 1 1 -0.5A0.5 0.5 0 0 1 0.5 -1" fill="none" stroke="currentColor" stroke-width=".56" stroke-linecap="round" stroke-linejoin="round"/><circle cx=".5" cy="-1" r=".42" fill="#DB8A2A"/></svg>';

  /** h("button.word", {onclick}, ...children); text is always set as text. */
  const h = (what, props = {}, ...children) => {
    const [tag, ...classes] = what.split(".");
    const el = document.createElement(tag);
    el.className = classes.join(" ");
    for (const [k, v] of Object.entries(props)) if (v !== undefined && v !== null && v !== false) k in el ? (el[k] = v) : el.setAttribute(k, v);
    el.append(...children.flat(9).filter((c) => c !== null && c !== undefined && c !== false));
    return el;
  };
  /** Words with formulas between dollar signs. Until KaTeX has arrived they stand as they were typed. */
  let katex = null;
  const rich = (s) => (katex ? s.split(/(\$[^$]+\$)/) : [s]).map((part) => {
    if (!katex || !/^\$[^$]+\$$/.test(part)) return part;
    const f = h("span");
    katex.render(part.slice(1, -1), f, { throwOnError: false });
    return f;
  });
  const many = (x, one) => `${x} ${one}${x === 1 ? "" : "s"}`;
  const here = () => decodeURIComponent(location.pathname).replace(/(.)\/$/, "$1");
  const clip = (s, most) => (s.length > most ? `${s.slice(0, most).trimEnd()}…` : s);


  // ---- naming a place on the page, and finding it again ----

  /** What an element says, with its formulas as they were typed. */
  function words(el) {
    const copy = el.cloneNode(true);
    for (const f of copy.querySelectorAll(".katex")) f.replaceWith(`$${f.querySelector("annotation")?.textContent ?? f.textContent}$`);
    for (const x of copy.querySelectorAll("style, script, .katex-error")) x.remove();
    return copy.textContent.replace(/\s+/g, " ").trim();
  }
  const PARTS = "p, li, h1, h2, h3, h4, figure, table, canvas, svg, form, fieldset, button, a.card, blockquote, dt, dd, summary, textarea, input, label, .katex-display, article, section, aside, header";
  /** The part of the page that a point belongs to, the smallest that one would speak of. */
  function part(el) {
    const small = el.closest(".katex-display, button, summary, canvas, svg, textarea, input, table") ?? el.closest(PARTS);
    if (!small) return null;
    // A drawing or a field is a part of its figure, unless it is most of the page.
    const whole = small.closest("figure, .drill, .pause, .pile, .aside, form, fieldset");
    const fits = whole && whole.getBoundingClientRect().height < innerHeight * .9;
    return !small.matches("button, p, li, summary, .katex-display") && fits ? whole : small;
  }
  const NAMES = [[".drill, .pause, .pile, fieldset, form", "Question"], ["figure, canvas, svg, .aside", "Figure"], ["button, summary", "Button"], [".katex-display", "Formula"], ["table", "Table"], ["h1, h2, h3, h4", "Heading"], ["li", "Point"], ["textarea, input", "Field"], ["p, blockquote, dd, dt", "Paragraph"]];
  const kind = (el) => NAMES.find(([css]) => el.matches(css))?.[1] ?? "Part";
  /** The way to an element from the nearest one with a name. */
  function way(el) {
    const steps = [];
    for (let x = el; x && x !== document.body; x = x.parentElement) {
      if (x.id) { steps.unshift(`#${window.CSS.escape(x.id)}`); break; }
      steps.unshift(`${x.localName}:nth-of-type(${[...x.parentElement.children].filter((y) => y.localName === x.localName).indexOf(x) + 1})`);
    }
    return steps.join(" > ");
  }
  function spot(el, chosen) {
    const heads = [...document.querySelectorAll("h1, h2, h3")].filter((x) => x === el || x.compareDocumentPosition(el) & Node.DOCUMENT_POSITION_FOLLOWING);
    // A scene shows something else at each step of its text, so say which step was on the screen.
    const beside = el.matches("canvas, svg") || !words(el) ? [...document.querySelectorAll("main p, article p, section p")].find((p) => { const b = p.getBoundingClientRect(); return b.height && b.top < innerHeight * .6 && b.bottom > innerHeight * .3; }) : null;
    return { kind: chosen ? "Words" : kind(el), way: way(el), quote: clip(chosen || words(el) || (beside ? `beside: ${words(beside)}` : ""), 280), heading: heads.length ? clip(words(heads.at(-1)), 120) : null, scroll: Math.round(scrollY), hash: location.hash };
  }
  function find(at) {
    if (!at) return null;
    let el = null;
    try { el = at.way && document.querySelector(at.way); } catch { /* an address of an older page */ }
    const start = at.quote?.replace(/^beside: /, "").replace(/…$/, "").slice(0, 60);
    if (el && (!start || at.quote.startsWith("beside: ") || words(el).includes(start))) return el;
    return (start && [...document.querySelectorAll("p, li, h1, h2, h3, figure, button, table")].find((x) => words(x).includes(start))) || el;
  }


  // ---- the bar ----

  customElements.define("arche-desk", class extends HTMLElement {
    connectedCallback() {
      if (this.root) return;
      this.root = this.attachShadow({ mode: "open" });
      this.root.innerHTML = `<link rel="stylesheet" href="/_desk/katex/katex.min.css"><style>${CSS}</style><div id="pins"></div><div id="over"></div><div id="side"></div><div id="foot"></div>`;
      for (const [style, file] of [["normal", "normal"], ["italic", "italic"]]) new FontFace("DeskSerif", `url(/_desk/type/newsreader-latin-400-${file}.woff2)`, { style }).load().then((f) => document.fonts.add(f)).catch(() => {});
      import("/_desk/katex/katex.mjs").then((m) => { katex = m.default; if (this.page) this.side(); });
      this.panel = null; // "comments", "changes" or null
      this.draft = null; // the comment that is being written: {spot, words, name?}
      this.path = here();
      this.mark = null;
      this.small = localStorage.getItem("desk:small") === "1";
      const last = sessionStorage.getItem("desk:last");
      sessionStorage.removeItem("desk:last");
      this.load().then(() => {
        if (last) this.undoable(JSON.parse(last));
        if (this.page.text?.changes && !this.small) { this.panel = "checks"; this.draw(); }
      });
      setInterval(() => this.moved(), 400);
      addEventListener("scroll", () => this.place(), { passive: true, capture: true });
      addEventListener("resize", () => this.place());
      document.addEventListener("selectionchange", () => { clearTimeout(this.soon); this.soon = setTimeout(() => this.offer(), 250); });
      addEventListener("keydown", (e) => this.key(e), true);
      const events = new EventSource("/_desk/api/events");
      events.addEventListener("data", () => this.load());
      addEventListener("pagehide", () => events.close());
    }

    async load() {
      const path = this.path;
      const page = await fetch(`/_desk/api/page?path=${encodeURIComponent(path)}`).then((r) => r.json()).catch(() => null);
      if (!page || path !== this.path) return;
      this.page = page;
      // The site was exchanged between this page and its bar: what is on the screen may be older than what the desk says.
      if (this.mark === null && page.made !== MADE && !this.asked) { this.asked = true; if (sessionStorage.getItem("desk:again") !== page.made) { sessionStorage.setItem("desk:again", page.made); return location.reload(); } }
      this.asked = true;
      this.mark ??= page.text?.mark ?? null; // the version that is on the screen
      // Words that were not kept, because the page was left or loaded again, come back.
      const kept = !this.draft && localStorage.getItem(`desk:draft:${path}`);
      if (kept) this.draft = JSON.parse(kept);
      this.draw();
    }
    /** The site changes pages without loading them, so look now and then where we are. */
    moved() {
      if (here() !== this.path) {
        this.path = here();
        this.mark = null;
        // Only a page that is loaded afresh gets the clock of the stories to come.
        if (this.path.startsWith("/day/") && !window.__later) return location.reload();
        this.panel = null;
        this.draft = null;
        this.stop();
        this.load();
      } else this.place();
    }
    async send(deed, what) {
      const res = await fetch(`/_desk/api/${deed}`, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify(what) }).catch(() => null);
      if (res?.ok) return true;
      this.say(res ? (await res.json()).says : "The desk is closed. Start it again.");
      return false;
    }
    say(words, act) {
      this.root.querySelector(".said")?.remove();
      const line = h("p.said", { role: "status" }, words, act);
      this.root.append(line);
      setTimeout(() => line.remove(), act ? 7000 : 3500);
    }
    undoable({ id, words }) {
      this.say(words, h("button", { onclick: async () => { if (await this.send("undo", { ids: [id] })) this.say("Taken back."); } }, "Undo"));
    }

    get open() { return this.page.comments.filter((c) => c.open); }

    async verdict(what, sure = false) {
      const { text, next } = this.page;
      if (what === "approve" && !sure && text.checks.lacks.length) { this.panel = "warn"; this.draft = null; return this.draw(); }
      if (!(await this.send("verdict", { texts: [{ id: text.id, mark: this.mark }], verdict: what, sure, how: "read" }))) return;
      const words = { approve: "Approved", back: "Sent back", reject: "Rejected" }[what] + `: ${clip(text.title, 60)}`;
      if (!next) return this.undoable({ id: text.id, words: `${words}. That was the last one.` });
      sessionStorage.setItem("desk:last", JSON.stringify({ id: text.id, words }));
      location.href = next.path;
    }

    draw() {
      if (!this.page) return;
      const { text, next, before, left } = this.page, open = this.open.length, foot = this.root.getElementById("foot");
      const home = h("a.home", { href: text?.beyond ? "/_desk/#beyond" : text ? "/_desk/#review" : "/_desk/", title: "To the desk", "aria-label": "To the desk" });
      home.innerHTML = MARK;
      const toggle = h("button.icon", { title: this.small ? "Show the bar" : "Make the bar small", "aria-label": this.small ? "Show the bar" : "Make the bar small", onclick: () => { this.small = !this.small; localStorage.setItem("desk:small", this.small ? "1" : "0"); if (this.small) this.panel = null; this.draw(); } }, this.small ? "›" : "‹");
      const comment = h("button.word", { title: "⌥C", onclick: () => this.point() }, "Comment");
      const list = this.page.comments.length > 0 && h("button.word", { "aria-expanded": String(this.panel === "comments"), onclick: () => this.show("comments") }, "Comments", h("i", {}, open || "✓"));
      const go = (to, sign, name, key) => h("button.icon", { disabled: !to, title: to ? `${name}: ${to.title} (${key})` : `No ${name.toLowerCase()} text`, "aria-label": `${name} text`, onclick: () => { location.href = to.path; } }, sign);
      let judge = [];
      if (text) {
        const decided = text.standing !== "open", old = text.mark !== this.mark;
        judge = [
          h("span.line"),
          decided && h("button.word", { onclick: () => this.send("undo", { ids: [text.id] }) }, "Undo"),
          !decided && open > 0 && h("button.word.back", { title: "⌥B", onclick: () => this.verdict("back") }, "Send back", h("span.long", {}, ` with ${many(open, "comment")}`)),
          !decided && old && h("button.word.main", { title: "This text changed after you opened it", onclick: () => location.reload() }, "Load the new version"),
          !decided && !old && !text.draft && !text.rests && h("button.word.main", { disabled: open > 0, title: open ? "A comment asks for a change, so this text cannot be approved now. Send it back, or delete the comment." : "⌥A", onclick: () => this.verdict("approve") }, "Approve"),
        ];
      }
      const stands = text && ({ approved: "Approved", back: `Sent back with ${many(open, "comment")}`, rejected: "Rejected" }[text.standing]
        ?? `${text.beyond ? text.beyond : text.trust ? "Waits for proofs" : text.rests ? "Being reworked" : text.changes ? "Correction to what is online" : text.draft ? "Still being written" : text.checks.lacks.length ? "Not finished" : "Finished"} · ${left} left`);
      foot.replaceChildren(h("div.bar", { role: "toolbar", "aria-label": "The desk" }, home, this.small ? [toggle, list] : [
        text && h("div.what", {}, h("b", { title: text.title }, text.title.replaceAll("$", "")), h("span", {}, stands)),
        text && h("button.word", { "aria-expanded": String(this.panel === "checks"), title: "What Lean has certified, and where Astra's review stands", onclick: () => this.show("checks") }, text.changes ? "Changes" : "Checks", h("i", {}, text.checks.lacks.length ? "!" : "✓"), text.look?.length > 0 && h("i", { title: "What to look at" }, ` ${text.look.length} to look at`)),
        this.page.verify && h("button.word", { "aria-expanded": String(this.panel === "verify"), title: "What this text lacks as it is online", onclick: () => this.show("verify") }, "Online", h("i", {}, this.page.verify.gaps.length)),
        comment, list, judge, h("span.line"),
        text ? [go(before, "←", "Previous", "⌥←"), go(next, "→", "Next", "⌥→")] : next && h("a.word", { href: next.path, style: "display:grid;place-items:center;text-decoration:none" }, "Next text to read"),
        toggle,
      ]));
      this.side();
      this.pins();
    }

    show(what) { this.panel = this.panel === what ? null : what; this.draft = null; this.draw(); }

    side() {
      const side = this.root.getElementById("side");
      if (this.draft) {
        // Drawn once, so that nothing that arrives meanwhile disturbs the writing.
        if (this.box?.draft !== this.draft) { this.box = this.composer(); side.replaceChildren(this.box); this.box.querySelector("textarea").focus(); }
        return;
      }
      this.box = null;
      const top = (title) => h("header", {}, h("h2", {}, title), h("button.plain", { onclick: () => this.show(this.panel) }, "Close"));
      const text = this.page.text;
      if (this.panel === "warn" && text) side.replaceChildren(h("section.panel.panel--warn", { role: "alertdialog", "aria-label": "Not finished" }, h("header", {}, h("h2", {}, "This text is not finished")),
        h("ul", {}, text.checks.lacks.map((l) => h("li", {}, rich(l)))), h("p.small", {}, "If it changes after your approval, you will be asked to read it again."),
        h("div.acts", { style: "margin-top:16px" }, h("button.go", { onclick: () => this.show("warn") }, "Do not approve yet"), h("button.plain", { onclick: () => this.verdict("approve", true) }, "Approve anyway"))));
      else if (this.panel === "checks" && text) side.replaceChildren(h("section.panel", { "aria-label": text.changes ? "Changes and checks" : "Checks" }, top(text.changes ? "Changes" : "Checks"),
        text.why && h("p.small.why", {}, text.asked ? "Why it comes to you: " : "Why you are not asked to read it: ", text.again ? "You judged it or commented on it before." : text.why),
        text.look?.length > 0 && h("div.look", {}, h("h3", {}, "What to look at"), text.look.map((l) => h("div", {}, h("button.spot", { title: "Show it on the page", onclick: () => this.go({ quote: l.at }) }, rich(`“${clip(l.at, 110)}”`)), h("p", {}, rich(l.ask))))),
        [["Lean", text.checks.lean.state, text.checks.lean.says], ["Astra", text.checks.astra.state, [text.checks.astra.says]]].map(([name, state, says]) => h(`div.check.check--${state}`, {}, h("b", {}, { done: "✓", open: "!", none: "–" }[state]), h("div", {}, h("h3", {}, `${name}: ${{ done: name === "Lean" ? "formalised" : "review finished", open: name === "Lean" ? "not all formalised" : "review not finished", none: name === "Lean" ? "not formalised" : "not asked" }[state]}`), says.map((line) => h("p.small", {}, rich(line)))))),
        text.rests && h("p.small", { style: "margin-top:12px" }, `${text.trust ? "" : "Being reworked. "}${text.rests}`),
        text.changes && h("h3.sub", {}, "What changed since it went online"), text.changes && !text.changes.length && h("p.small", {}, "Only links or marks changed, no words."),
        (text.changes ?? []).map((p) => h("p.change", {}, p.map(([how, w]) => h(how === "+" ? "ins" : how === "-" ? "del" : "span", {}, rich(w)))))));
      else if (this.panel === "verify" && this.page.verify) { const v = this.page.verify; side.replaceChildren(h("section.panel", { "aria-label": "Still to verify" }, top("Still to verify"),
        h("p.small.why", {}, "What this text lacks as it is online now."), v.words.map((w, i) => h("div.check.check--open", {}, h("b", {}, "!"), h("div", {}, h("h3", {}, w), v.mends.includes(v.gaps[i]) && h("p.small", {}, "Closed with the next release.")))),
        v.matters.map((m) => h("p.change", {}, rich(m.say))),
        h("div.acts", { style: "margin-top:16px" }, h("button.go", { onclick: async () => { if (await this.send("wish", { items: [{ id: v.id, title: v.title }], wish: v.wish ? null : "first" })) this.say(v.wish ? "Taken back." : "Noted for Claude. Hand it over at the desk."); } }, v.wish ? "No longer first" : "Ask Claude to do it first"), /^https:/.test(v.said ?? "") && h("a.plain", { href: v.said, target: "_blank", rel: "noopener" }, "Astra's last review")))); }
      else if (this.panel === "comments" && this.page.comments.length) side.replaceChildren(h("section.panel", { "aria-label": "Comments" }, top("Comments"), this.page.comments.map((c) => this.one(c)),
        this.page.text?.standing === "open" && h("div.last", {}, this.reject())));
      else side.replaceChildren();
    }
    /** A text that should not exist at all. Rare, so it stands apart from the bar and asks once more. */
    reject() {
      const b = h("button.plain", { onclick: () => { if (b.sure) return this.verdict("reject"); b.sure = true; b.textContent = "Sure? It will not be mended, but dropped"; setTimeout(() => { b.sure = false; b.textContent = "Reject this text altogether"; }, 4000); } }, "Reject this text altogether");
      return b;
    }
    one(c) {
      const at = c.spot;
      return h(`article.one${c.open ? "" : ".one--done"}`, {},
        at && h("button.spot", { title: "Show it on the page", onclick: () => this.go(at) }, rich([at.kind, at.quote && `“${clip(at.quote, 110)}”`].filter(Boolean).join(": "))),
        h("p.words", {}, c.words),
        c.reply && h("p.reply", {}, c.reply.words),
        h("div.acts", {}, h("button.plain", { onclick: () => { this.draft = { name: c.name, spot: at, words: c.words }; this.side(); } }, "Edit"), h("button.plain", { onclick: () => this.send("uncomment", { name: c.name }) }, "Delete"), c.handed && c.open && h("span.small", {}, "Claude has it")));
    }
    composer() {
      const d = this.draft;
      const box = h("textarea", { placeholder: "What should change?", "aria-label": "Your comment", value: d.words ?? "", oninput: () => { d.words = box.value; localStorage.setItem(`desk:draft:${this.path}`, JSON.stringify(d)); ok.disabled = !box.value.trim(); }, onkeydown: (e) => { e.stopPropagation(); if (e.key === "Enter" && (e.metaKey || e.ctrlKey)) ok.click(); if (e.key === "Escape") this.leave(); } });
      const ok = h("button.go", { disabled: !box.value.trim(), title: "⌘ Enter", onclick: async () => {
        ok.disabled = true;
        const name = d.name ?? `c${Date.now().toString(36)}${Math.random().toString(36).slice(2, 6)}`;
        if (!(await this.send("comment", { name, words: box.value, text: this.page.text?.id ?? null, mark: this.mark, path: this.path, title: this.page.text?.title ?? document.title, spot: d.spot }))) { ok.disabled = false; return; }
        localStorage.removeItem(`desk:draft:${this.path}`);
        this.draft = null;
        this.panel = "comments";
        this.load();
      } }, "Keep");
      const panel = h("section.panel", { "aria-label": "A comment" }, h("header", {}, h("h2", {}, d.name ? "Change the comment" : "A comment")),
        d.spot && h("p.spot", {}, rich([d.spot.kind, d.spot.quote && `“${clip(d.spot.quote, 160)}”`].filter(Boolean).join(": "))), box,
        h("div.acts", { style: "margin-top:14px" }, ok, h("button.plain", { onclick: () => this.leave() }, "Cancel")));
      panel.draft = d;
      return panel;
    }
    leave() { this.draft = null; localStorage.removeItem(`desk:draft:${this.path}`); this.side(); }

    go(at) {
      const el = find(at);
      if (!el) return this.say("That part is not on the page any more.");
      el.scrollIntoView({ block: "center", behavior: matchMedia("(prefers-reduced-motion: reduce)").matches ? "auto" : "smooth" });
      setTimeout(() => { const ring = this.ring(el); this.root.getElementById("over").append(ring); setTimeout(() => ring.remove(), 1600); }, 450);
    }
    ring(el, name) {
      const b = el.getBoundingClientRect();
      return h("div.ring", { style: `left:${b.left - 6}px;top:${b.top - 6}px;width:${b.width + 12}px;height:${b.height + 12}px` }, name && h("span", {}, name));
    }

    /** Pointing: the part under the pointer is ringed, and a click opens a comment on it. */
    point() {
      const over = this.root.getElementById("over");
      const chosen = this.chosen;
      if (chosen) return this.begin(chosen);
      if (over.firstChild) return this.stop();
      let el = null, ring = null;
      const cover = h("div.cover", {
        onpointermove: (e) => {
          const under = document.elementsFromPoint(e.clientX, e.clientY).find((x) => x !== this);
          const now = under && part(under);
          if (now === el) return;
          el = now;
          ring?.remove();
          if (el) over.insertBefore(ring = this.ring(el, kind(el)), cover);
        },
        onclick: () => { const at = el && spot(el); this.stop(); this.begin(at); },
      });
      over.replaceChildren(cover, h("p.hint", {}, "Click what you mean. Beside the text: the whole page. Esc stops."));
    }
    stop() { this.root.getElementById("over").replaceChildren(); }
    begin(at) {
      this.root.querySelector(".chip")?.remove();
      this.chosen = null;
      this.draft = { spot: at ?? null, words: "" };
      this.panel = "comments";
      this.side();
    }
    /** Words that are marked on the page can be commented on at once. */
    offer() {
      this.root.querySelector(".chip")?.remove();
      this.chosen = null;
      const s = getSelection(), some = s && !s.isCollapsed && s.toString().trim();
      if (!some || !s.rangeCount || this.draft || !document.body.contains(s.anchorNode)) return;
      const range = s.getRangeAt(0), b = range.getBoundingClientRect(), from = range.commonAncestorContainer;
      const inside = from.nodeType === 1 ? from : from.parentElement;
      if (inside.closest("textarea, input, [contenteditable=true]") || !b.width) return;
      const holder = h("div");
      holder.append(range.cloneContents());
      this.chosen = spot(inside.closest(PARTS) ?? inside, words(holder));
      this.root.append(h("button.chip", { style: `left:${Math.min(Math.max(b.left + b.width / 2, 60), innerWidth - 60)}px;top:${Math.min(b.bottom + 10, innerHeight - 110)}px`, onpointerdown: (e) => { e.preventDefault(); this.begin(this.chosen); } }, "Comment"));
    }

    pins() {
      this.marks = this.page.comments.filter((c) => c.spot).map((c, i) => ({ at: c.spot, pin: h(`button.pin${c.open ? "" : ".pin--done"}`, { title: clip(c.words, 120), "aria-label": `Comment ${i + 1}`, onclick: () => { this.panel = "comments"; this.draft = null; this.draw(); } }, String(i + 1)) }));
      this.root.getElementById("pins").replaceChildren(...this.marks.map((m) => m.pin));
      this.place();
    }
    place() {
      for (const m of this.marks ?? []) {
        if (!m.el?.isConnected) m.el = find(m.at);
        const b = m.el?.getBoundingClientRect();
        const seen = b && b.height > 0 && b.bottom > 0 && b.top < innerHeight;
        m.pin.style.display = seen ? "" : "none";
        if (seen) { m.pin.style.left = `${Math.max(2, Math.min(b.left - 34, innerWidth - 30))}px`; m.pin.style.top = `${b.top}px`; }
      }
    }

    key(e) {
      if (e.key === "Escape" && this.root.getElementById("over").firstChild) { e.preventDefault(); e.stopPropagation(); return this.stop(); }
      if (!e.altKey || e.metaKey || e.ctrlKey || !this.page) return;
      // In a field these keys write letters or move by words.
      const at = document.activeElement;
      if (this.draft || at?.matches?.("textarea, input, select, math-field, [contenteditable=true]")) return;
      const { text, next, before } = this.page, open = this.open.length, free = text?.standing === "open";
      const act = { KeyC: () => this.point(), KeyA: free && !open && !text.draft && !text.rests && (() => this.verdict("approve")), KeyB: free && open && (() => this.verdict("back")), ArrowRight: next && (() => { location.href = next.path; }), ArrowLeft: before && (() => { location.href = before.path; }) }[e.code];
      if (!act) return;
      e.preventDefault();
      e.stopPropagation();
      act();
    }
  });
  const start = () => document.documentElement.append(document.createElement("arche-desk"));
  document.readyState === "complete" ? start() : addEventListener("load", start);
})();
