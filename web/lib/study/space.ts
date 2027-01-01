// Where things written stand. A space turns a point of the screen into a place that lasts: beside a
// passage of a page, over the crown, or at a point of a whiteboard.

export interface Matrix {
  x: number;
  y: number;
  k: number;
}
export interface Space {
  anchorAt(x: number, y: number): { key: string; quote?: string };
  /** From the coordinates of an anchor to pixels of the layer. Null when it is not on the page now. */
  matrix(key: string): Matrix | null;
  toLayer(x: number, y: number): [number, number];
  watch(f: () => void): () => void;
  /** How often the page has changed since: what was found on it before may be gone. */
  turn?(): number;
  /** For a space one can move about in. */
  pan?(dx: number, dy: number): void;
  zoom?(x: number, y: number, by: number): void;
}

const hash = (s: string) => {
  let h = 5381;
  for (let i = 0; i < s.length; i++) h = ((h * 33) ^ s.charCodeAt(i)) >>> 0;
  return h.toString(36);
};
const BLOCKS = "h1, h2, h3, p, li, summary, blockquote, .katex-display, figure, .check, .answer";

/** The words of a passage. KaTeX writes every formula twice, once for screen readers: one is enough. */
export function wordsOf(el: Element): string {
  const copy = el.cloneNode(true) as Element;
  copy.querySelectorAll(".katex-mathml, .aside, input").forEach((x) => x.remove());
  return (copy.textContent ?? "").replace(/[\s\u200b]+/g, " ").trim();
}

/** The name of a page, from its heading. */
export const titleOf = (h: Element | null) => (h ? (h.getAttribute("data-plain") ?? wordsOf(h)).trim() : "");

/** A page of text. A place is a passage, known by its words, so that it is found again at any width. */
export function pageSpace(box: HTMLElement): Space {
  let index = new Map<string, HTMLElement>();
  let keys = new Map<HTMLElement, string>();
  let turn = 0;
  const read = () => {
    turn++;
    index = new Map();
    keys = new Map();
    const seen = new Map<string, number>();
    for (const el of (box.querySelector("main") ?? box).querySelectorAll<HTMLElement>(BLOCKS)) {
      if (el.closest("[data-study]")) continue;
      // An exercise is known by its question, which does not change when it is answered.
      const words = ((el.matches(".check") ? el.querySelector(".check__question") : el)?.textContent ?? "").trim().slice(0, 160);
      const h = `${el.tagName}${hash(words)}`;
      const n = seen.get(h) ?? 0;
      seen.set(h, n + 1);
      const key = n ? `${h}.${n}` : h;
      index.set(key, el);
      keys.set(el, key);
    }
  };
  read();
  return {
    turn: () => turn,
    anchorAt(_, y) {
      let best: HTMLElement | null = null;
      let near = Infinity;
      for (const el of index.values()) {
        // To ask for the place of something in a shut fold has the whole fold laid out, and a page may have dozens.
        if (el.checkVisibility?.() === false) continue;
        const r = el.getBoundingClientRect();
        if (!r.width || !r.height) continue;
        // The nearest passage up or down, and of several the smallest.
        const d = Math.max(r.top - y, y - r.bottom, 0) + r.height / 1e4;
        if (d < near) {
          near = d;
          best = el;
        }
      }
      if (!best) return { key: "" };
      return { key: keys.get(best)!, quote: wordsOf(best).slice(0, 90) };
    },
    matrix(key) {
      const b = box.getBoundingClientRect();
      if (!key) return { x: 0, y: 0, k: 1 };
      const r = index.get(key)?.getBoundingClientRect();
      return r && r.width ? { x: r.left - b.left, y: r.top - b.top, k: 1 } : null;
    },
    toLayer(x, y) {
      const b = box.getBoundingClientRect();
      return [x - b.left, y - b.top];
    },
    watch(f) {
      let wait = 0;
      const size = new ResizeObserver(f);
      size.observe(box);
      const change = new MutationObserver((list) => {
        if (list.every((m) => (m.target as Element).closest?.("[data-study]"))) return;
        clearTimeout(wait);
        wait = window.setTimeout(() => (read(), f()), 60);
      });
      change.observe(box, { childList: true, subtree: true });
      box.addEventListener("toggle", f, true);
      void document.fonts.ready.then(f);
      return () => {
        clearTimeout(wait);
        size.disconnect();
        change.disconnect();
        box.removeEventListener("toggle", f, true);
      };
    },
  };
}

/** What the crown must tell for one to write on it. */
export interface Garden {
  anchors(): { key: string; quote: string; x: number; y: number }[];
  scale(): number;
  onFrame: (() => void) | null;
}
/** The crown: a place is measured from the middle of the nearest inquiry, and moves with it. */
export function gardenSpace(stage: HTMLElement, garden: () => Garden | undefined): Space {
  return {
    anchorAt(x, y) {
      const b = stage.getBoundingClientRect();
      const near = garden()
        ?.anchors()
        .map((a) => ({ ...a, d: Math.hypot(a.x - (x - b.left), a.y - (y - b.top)) }))
        .sort((p, q) => p.d - q.d)[0];
      return near ? { key: near.key, quote: near.quote } : { key: "" };
    },
    matrix(key) {
      const g = garden();
      const a = g?.anchors().find((o) => o.key === key);
      return a ? { x: a.x, y: a.y, k: g!.scale() } : null;
    },
    toLayer(x, y) {
      const b = stage.getBoundingClientRect();
      return [x - b.left, y - b.top];
    },
    watch(f) {
      let live = true;
      // The engine is made anew when the window changes much; the hook is set again when it is.
      const hook = () => {
        const g = garden();
        if (g && !g.onFrame) (g.onFrame = f), f();
        if (live) setTimeout(hook, 400);
      };
      hook();
      return () => {
        live = false;
        const g = garden();
        if (g) g.onFrame = null;
      };
    },
  };
}

/** An endless sheet, seen from somewhere at some distance. */
export function boardSpace(box: HTMLElement, view: Matrix, moved: (v: Matrix) => void): Space {
  const told = new Set<() => void>();
  const go = () => {
    moved(view);
    told.forEach((f) => f());
  };
  const local = (x: number, y: number): [number, number] => {
    const b = box.getBoundingClientRect();
    return [x - b.left, y - b.top];
  };
  return {
    anchorAt: () => ({ key: "" }),
    matrix: () => view,
    toLayer: local,
    watch(f) {
      told.add(f);
      return () => void told.delete(f);
    },
    pan(dx, dy) {
      view.x += dx;
      view.y += dy;
      go();
    },
    zoom(x, y, by) {
      const [u, v] = local(x, y);
      const k = Math.min(6, Math.max(0.08, view.k * by));
      view.x = u - ((u - view.x) * k) / view.k;
      view.y = v - ((v - view.y) * k) / view.k;
      view.k = k;
      go();
    },
  };
}
