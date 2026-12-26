// What the four trials share: small Markdown with KaTeX, the reader's own words, the foot of a page.
import katex from "./katex/katex.mjs";

const SITE = "https://www.arche.academy";
const esc = (s) => s.replace(/&/g, "&amp;").replace(/</g, "&lt;");
export const tex = (s, displayMode = false) => katex.renderToString(s, { displayMode, throwOnError: false });

/** `$…$`, `$$…$$`, `*…*`, `**…**` and links; `R:` is a reading and `Q:` an inquiry of the site. */
export function inline(s) {
  const kept = [];
  const keep = (h) => `\u0001${kept.push(h) - 1}\u0002`;
  return esc(s)
    .replace(/\$\$([\s\S]+?)\$\$/g, (_, t) => keep(tex(t.replace(/&lt;/g, "<").replace(/&amp;/g, "&"), true)))
    .replace(/\$([^$]+?)\$/g, (_, t) => keep(`<span class="m">${tex(t.replace(/&lt;/g, "<").replace(/&amp;/g, "&"))}</span>`))
    .replace(/\[([^\]]+)\]\(([RQ]):([^)]+)\)/g, (_, t, k, id) => `<a href="${SITE}/${k === "R" ? "read" : "inquiry"}/${id}" target="_blank" rel="noopener">${t}</a>`)
    .replace(/\[([^\]]+)\]\((https:[^)]+)\)/g, '<a href="$2" target="_blank" rel="noopener">$1</a>')
    .replace(/\*\*([^*]+)\*\*/g, "<b>$1</b>")
    .replace(/\*([^*]+)\*/g, "<i>$1</i>")
    .replace(/\u0001(\d+)\u0002/g, (_, i) => kept[+i]);
}
export const md = (s) =>
  s
    .trim()
    .split(/\n\s*\n/)
    .map((p) => (/^- /.test(p) ? `<ul>${p.split(/\n(?=- )/).map((l) => `<li>${inline(l.slice(2))}</li>`).join("")}</ul>` : /^\d\. /.test(p) ? `<ol>${p.split(/\n(?=\d\. )/).map((l) => `<li>${inline(l.slice(3))}</li>`).join("")}</ol>` : `<p>${inline(p)}</p>`))
    .join("");

export const el = (html) => {
  const t = document.createElement("template");
  t.innerHTML = html.trim();
  return t.content.firstElementChild;
};

export const store = {
  get(k, or) {
    try {
      return JSON.parse(localStorage.getItem(`inq:${k}`)) ?? or;
    } catch {
      return or;
    }
  },
  set(k, v) {
    try {
      localStorage.setItem(`inq:${k}`, JSON.stringify(v));
    } catch {
      /* the page works without it */
    }
  },
};

/** A question that the reader answers in their own words before ours are shown. Both stay beside each other. */
export function say(id, ask, ours, { label = "Compare with a proof", first = "" } = {}) {
  const box = el(`<div class="say"><div class="say__ask">${md(ask)}</div><label class="say__you"><span>In your words</span><textarea id="say-${id}" rows="2"></textarea></label><button type="button">${label}</button><div class="say__ours" hidden>${md(ours)}</div></div>`);
  const area = box.querySelector("textarea");
  const ours_ = box.querySelector(".say__ours");
  const button = box.querySelector("button");
  area.value = store.get(`say:${id}`, first);
  const grow = () => {
    area.style.height = "auto";
    if (area.scrollHeight) area.style.height = `${area.scrollHeight + 2}px`;
  };
  area.addEventListener("input", () => {
    store.set(`say:${id}`, area.value);
    grow();
  });
  requestAnimationFrame(grow);
  button.addEventListener("click", () => {
    ours_.hidden = !ours_.hidden;
    button.textContent = ours_.hidden ? label : "Fold it away";
    box.dispatchEvent(new CustomEvent("told", { bubbles: true }));
  });
  return box;
}

/** The foot: what was found, the readings with the reason to open each, and what stays open. */
export function foot({ found, readings, alone, near }) {
  return el(`<footer class="foot">
    <section class="foot__found"><h2>${found.title ?? "What you have in hand"}</h2>${md(found.text)}</section>
    <section><h2>Go deeper where you want to</h2><ul class="foot__list">${readings.map(([id, name, why]) => `<li><a href="${SITE}/read/${id}" target="_blank" rel="noopener">${inline(name)}</a><span>${inline(why)}</span></li>`).join("")}</ul></section>
    <section><h2>Still open for you</h2>${md(alone)}</section>
    <section><h2>Next to it</h2><ul class="foot__list">${near.map(([id, name, why]) => `<li><a href="${SITE}/inquiry/${id}" target="_blank" rel="noopener">${inline(name)}</a><span>${inline(why)}</span></li>`).join("")}</ul></section>
  </footer>`);
}
export const calm = () => matchMedia("(prefers-reduced-motion: reduce)").matches;
/** Runs `f(0…1)` for `ms`; returns a promise. */
export const glide = (ms, f) =>
  new Promise((done) => {
    if (calm()) return f(1), done();
    const t0 = performance.now();
    const go = (t) => {
      const u = Math.min(1, (t - t0) / ms);
      f(u < 0 ? 0 : u * u * (3 - 2 * u));
      if (u < 1) requestAnimationFrame(go);
      else done();
    };
    requestAnimationFrame(go);
  });

/** What the reader has found, one line for each question. A line is empty until it is found, or until somebody asks to see it. */
export function ledger(id, rows, title = "What you have found") {
  const box = el(`<section class="ledger"><h2>${title}</h2><ol></ol><button type="button">Show what is missing</button></section>`);
  const list = box.querySelector("ol");
  const all = box.querySelector("button");
  let had = store.get(`found:${id}`, []);
  let shown = false;
  const draw = () => {
    list.innerHTML = rows
      .map(([key, ask, text]) => {
        const has = had.includes(key);
        return `<li class="${has ? "has" : shown ? "told" : "not"}"><p class="ledger__ask">${inline(ask)}</p>${has || shown ? `<div class="ledger__text">${md(text)}</div>` : '<p class="ledger__gap">not found yet</p>'}</li>`;
      })
      .join("");
    all.hidden = had.length >= rows.length;
    all.textContent = shown ? "Hide what is missing" : "Show what is missing";
  };
  all.addEventListener("click", () => {
    shown = !shown;
    draw();
  });
  draw();
  return {
    box,
    has: (key) => had.includes(key),
    find(key) {
      if (had.includes(key)) return false;
      had = [...had, key];
      store.set(`found:${id}`, had);
      draw();
      return true;
    },
  };
}
