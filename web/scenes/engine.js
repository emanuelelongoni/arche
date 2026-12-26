// What the scenes of the treatises share: one canvas that stands still while the text moves past it and drives it.
export const $ = (s, r = document) => r.querySelector(s);
export const $$ = (s, r = document) => [...r.querySelectorAll(s)];
export const clamp = (x, a = 0, b = 1) => Math.max(a, Math.min(b, x));
export const mix = (a, b, t) => a + (b - a) * t;
export const ease = (t) => t * t * (3 - 2 * t);
export const seg = (p, a, b) => ease(clamp((p - a) / (b - a)));

/** Whether the reader has asked for less motion. */
export const still = typeof matchMedia === "function" && matchMedia("(prefers-reduced-motion: reduce)").matches;

let context = null;
/** Sound begins only when a reader presses something. */
export const audio = () => {
  context ??= new AudioContext();
  context.resume();
  return context;
};
/** What is sounding now, and how to stop it. */
export const sound = { stop: () => {} };

/** What a reader has done once already, so that the picture need not say any more that it can be done. */
export const used = {};
/** A word on the picture that says what one can do there. */
export const hint = (g, key, text, x, y, alpha, colour, font, align = "center") => {
  if (used[key]) return;
  g.save();
  g.globalAlpha = alpha * (still ? 0.85 : 0.62 + 0.25 * Math.sin(performance.now() / 500));
  g.fillStyle = colour;
  g.font = font;
  g.textAlign = align;
  g.fillText(text, x, y);
  g.restore();
};

/** How many pixels a marked sentence has passed the reading line; negative while it is still to come. */
export const past = (o, id) => {
  const e = (o.an[id] ??= $(`[data-at=${id}]`, o.el));
  return innerHeight * (o.narrow ? 0.8 : 0.58) - e.getBoundingClientRect().top;
};

/** The canvas has the pixels of the screen; `r` is the part of it beside the text. */
const size = (o) => {
  const c = o.cv;
  const w = c.clientWidth;
  const h = c.clientHeight;
  const d = Math.min(2, devicePixelRatio || 1);
  if (c.width !== Math.round(w * d) || c.height !== Math.round(h * d)) {
    c.width = Math.round(w * d);
    c.height = Math.round(h * d);
    o.dirty = true;
  }
  const narrow = w < 1001;
  // The column of text is 38 per cent of the window wide, and at most 35rem.
  const x0 = Math.max(w * 0.46, Math.min(w * 0.04 + 590, w * 0.42 + 104));
  Object.assign(o, { w, h, d, narrow });
  // A phone held sideways has little height, so less of it is left empty.
  const m = Math.min(40, h * 0.12);
  o.r = narrow ? { x: 26, y: m, w: w - 52, h: h - 1.8 * m } : { x: x0, y: h * 0.13, w: w - x0 - Math.max(24, w * 0.035), h: h * 0.74 };
};

/** Where one is: whole numbers while a section is being read, in between while the next one comes up. `q` runs from 0 to 1 within it. */
const progress = (o) => {
  const s = o.stops;
  const H = innerHeight;
  const on = o.narrow ? 0.97 : 0.93;
  const off = o.narrow ? 0.62 : 0.3;
  let i = 0;
  for (let k = 1; k < s.length; k++) if (s[k].getBoundingClientRect().top < H * on) i = k;
  if (!i) {
    o.q = clamp(-s[0].getBoundingClientRect().top / Math.max(1, s[0].offsetHeight - H));
    return 0;
  }
  const b = s[i].getBoundingClientRect();
  const u = clamp((H * on - b.top) / (H * (on - off)));
  o.q = u < 1 ? 0 : clamp((H * off - b.top) / Math.max(1, b.height - H * (1 - off)));
  return i - 1 + u;
};

/** Runs a scene on an article until the function that comes back is called. */
export const run = (scene, el) => {
  // A copy, so that a page visited twice begins anew.
  const o = Object.assign(Object.create(null), scene);
  Object.assign(o, { el, cv: $("canvas", el), stops: $$(".part", el), an: {}, dirty: true });
  size(o);
  o.setup();
  document.fonts?.ready.then(() => (o.dirty = true));
  let frame = 0;
  const loop = (t) => {
    size(o);
    // While the page is being laid out, or is being left, there may be nothing to draw on.
    if (o.r.w > 40 && o.r.h > 40) {
      o.p = progress(o);
      o.draw(o.p, t / 1000, o);
    }
    frame = requestAnimationFrame(loop);
  };
  frame = requestAnimationFrame(loop);
  return () => {
    cancelAnimationFrame(frame);
    sound.stop();
  };
};
