// Small Markdown with KaTeX for the words of a piece, what a piece keeps in this browser, and a movement that respects "less motion".
import katex from "katex";

const esc = (s) => s.replace(/&/g, "&amp;").replace(/</g, "&lt;");
export const tex = (s, displayMode = false) => katex.renderToString(s, { displayMode, throwOnError: false });

/** `$…$`, `$$…$$`, `*…*`, `**…**` and links; `R:` is a reading, `Q:` an inquiry and `A:` an entry of the library. */
export function inline(s) {
  const kept = [];
  const keep = (h) => `\u0001${kept.push(h) - 1}\u0002`;
  const open = (t) => t.replace(/&lt;/g, "<").replace(/&amp;/g, "&");
  return esc(s)
    .replace(/\$\$([\s\S]+?)\$\$/g, (_, t) => keep(tex(open(t), true)))
    .replace(/\$([^$]+?)\$/g, (_, t) => keep(`<span class="m">${tex(open(t))}</span>`))
    .replace(/\[([^\]]+)\]\(([RQA]):([^)]+)\)/g, (_, t, k, id) => `<a href="/${{ R: "read", Q: "inquiry", A: "atom" }[k]}/${id}">${t}</a>`)
    .replace(/\[([^\]]+)\]\((https:[^)]+)\)/g, '<a href="$2" target="_blank" rel="noopener">$1</a>')
    .replace(/\*\*([^*]+)\*\*/g, "<b>$1</b>")
    .replace(/\*([^*]+)\*/g, "<i>$1</i>")
    .replace(/\u0001(\d+)\u0002/g, (_, i) => kept[+i]);
}
const list = (tag, items, cut) => `<${tag}>${items.map((l) => `<li>${inline(l.slice(cut))}</li>`).join("")}</${tag}>`;
/** Paragraphs and lists. A list may follow a line of text without an empty line between. */
export const md = (s) =>
  s
    .trim()
    .replace(/^(?!- )(.+)\n(?=- |1\. )/gm, "$1\n\n")
    .split(/\n\s*\n/)
    .map((p) => (/^- /.test(p) ? list("ul", p.split(/\n(?=- )/), 2) : /^\d\. /.test(p) ? list("ol", p.split(/\n(?=\d\. )/), 3) : `<p>${inline(p)}</p>`))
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
