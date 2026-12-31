// Draws the crown and answers pointer, wheel and keys. One canvas; nothing is drawn while nothing moves.
import { fly, type Flight, type View } from "./flight";
import { chance, clamp, lerp, onCubic, smooth, tangent, TAU, turn, type Cubic } from "./geometry";
import { layCrown, type Crown, type Tie } from "./layout";
import { clearing, nameOf, samePick, tiesOf, type CrownIn, type Distance, type Pick } from "./types";

type Rgb = [number, number, number];
const css = (c: Rgb, a = 1) => `rgba(${c[0] | 0},${c[1] | 0},${c[2] | 0},${a})`;
const mix = (a: Rgb, b: Rgb, t: number): Rgb => [lerp(a[0], b[0], t), lerp(a[1], b[1], t), lerp(a[2], b[2], t)];

/** The leaf of the mark: what two equal circles share, each through the middle of the other. From (0, 0) to (0, -1). */
const HALF = 1 / Math.sqrt(3);
const leafPath = () => {
  const p = new Path2D();
  p.arc(-HALF / 2, -0.5, HALF, Math.PI / 3, -Math.PI / 3, true);
  p.arc(HALF / 2, -0.5, HALF, (-2 * Math.PI) / 3, (2 * Math.PI) / 3, true);
  p.closePath();
  return p;
};
/** The half of it that lies in the shade. */
const shadePath = () => {
  const p = new Path2D();
  p.arc(-HALF / 2, -0.5, HALF, Math.PI / 3, -Math.PI / 3, true);
  p.closePath();
  return p;
};
const VEINS = "M0 -.04V-.9M0 -.24Q.12 -.3 .19 -.45M0 -.24Q-.12 -.3 -.19 -.45M0 -.46Q.1 -.52 .16 -.66M0 -.46Q-.1 -.52 -.16 -.66";

interface Leaf {
  x: number;
  y: number;
  angle: number;
  long: number;
}
/** Left, top, right and bottom, on the screen. */
type Box = [number, number, number, number];
/** The plant as it was drawn last, and what it was drawn for. */
interface Kept {
  ctx: CanvasRenderingContext2D;
  looks: string;
  view: View;
}
interface Told {
  text: string;
  x: number;
  y: number;
  /** Where the words begin: at x, on both sides of it, or before it. */
  align: "left" | "center" | "right";
  font: string;
  size: number;
  lines: string[];
  width: number;
  colour: Rgb;
  alpha: number;
  pick: Pick | null;
  reading?: [number, number];
}
export interface Hooks {
  onPick(p: Pick | null): void;
  onLevel(l: Distance): void;
  onSettle(): void;
  /** What stands in the middle: an inquiry, or null for the beginnings. */
  onMiddle(i: number | null): void;
  open(href: string, newTab: boolean): void;
}
export interface Inset {
  left: number;
  right: number;
  top: number;
  bottom: number;
}

/** From how much room an inquiry has on the screen: what has a name there. */
const PARTS = 72;
const INQUIRIES = 150;
const READINGS = 400;

export class CrownEngine {
  view: View = { x: 0, y: 0, k: 1 };
  /** Called after each frame, for what is written on the crown. */
  onFrame: (() => void) | null = null;
  picked: Pick | null = null;
  middle: number | null = null;
  inset: Inset = { left: 0, right: 0, top: 56, bottom: 72 };

  private ctx: CanvasRenderingContext2D;
  private w = 1;
  private h = 1;
  private dpr = 1;
  private stretch: [number, number] = [1, 1];
  private tall = false;
  private n: number;
  private ties: Tie[];
  private X: Float64Array;
  private Y: Float64Array;
  private crown: Crown;
  private first: Crown;
  private names: { x: number; y: number }[];
  private roomy: Float64Array;
  private load: Float64Array;
  private order: number[] = [];
  /** From the middle outwards: in this order it grows and is drawn, so that what is outside lies on top. */
  private outward: number[] = [];
  /** Counts how often the places of things have changed. */
  private turns = 0;
  private kept: Kept | null = null;
  private growing: { wood: CanvasRenderingContext2D; leaves: CanvasRenderingContext2D; looks: string; view: View; done: number } | null = null;
  private wood: { c: Cubic; w0: number; w1: number; stem: boolean }[] = [];
  private twig: Cubic[] = [];
  private leaves: Leaf[][] = [];
  private hue!: Rgb[];
  private pale!: Rgb[];
  private seeds: number[];
  private needy: Set<number>;
  private raf = 0;
  private last = 0;
  private flight: { f: Flight; t: number; ms: number } | null = null;
  private morph: { x: Float64Array; y: Float64Array; names: { x: number; y: number }[]; t: number } | null = null;
  private push = { x: 0, y: 0 };
  private grown = 1;
  private settled = true;
  private light: Float64Array;
  private hover: { inquiry: number; reading: number } | null = null;
  private words = new Map<string, number>();
  private wraps = new Map<string, string[]>();
  private told: Told[] = [];
  private shown = new Map<string, number>();
  private family = "serif";
  private pointers = new Map<number, { x: number; y: number }>();
  private press: { x: number; y: number; at: number; moved: boolean } | null = null;
  private level: Distance | null = null;
  private stop = new AbortController();
  private seen: ResizeObserver;
  private leaf = leafPath();
  private shade = shadePath();
  private veins = new Path2D(VEINS);
  private c!: Record<"air" | "white" | "ink" | "ink3" | "ink4" | "ink5" | "moss" | "sage" | "canopy" | "deep" | "tint" | "sun", Rgb>;

  /** Takes the colours of the page, again when its light has changed. */
  dress() {
    const style = getComputedStyle(this.canvas);
    const get = (name: string): Rgb => {
      const hex = style.getPropertyValue(name).trim().slice(1);
      const v = parseInt(hex.length === 3 ? [...hex].map((d) => d + d).join("") : hex, 16);
      return [(v >> 16) & 255, (v >> 8) & 255, v & 255];
    };
    this.c = { air: get("--air"), white: get("--air-2"), ink: get("--ink"), ink3: get("--ink-3"), ink4: get("--ink-4"), ink5: get("--ink-5"), moss: get("--moss"), sage: get("--sage"), canopy: get("--canopy"), deep: get("--canopy-deep"), tint: get("--canopy-tint"), sun: get("--sun") };
    // The green turns with the place in the crown, without a border anywhere. A leaf keeps its green when the crown is turned.
    const [olive, teal] = [get("--leaf-warm"), get("--leaf-cool")];
    this.hue = this.first.x.map((x, i) => {
      const side = clamp(0.5 + (x * 0.8 + this.first.y[i] * 0.45) * 0.72);
      return side < 0.5 ? mix(olive, this.c.canopy, side * 2) : mix(this.c.canopy, teal, side * 2 - 1);
    });
    this.pale = this.hue.map((h) => mix(h, this.c.tint, 0.62));
    this.kept = this.growing = null;
    this.settled && this.wake();
  }
  constructor(
    private canvas: HTMLCanvasElement,
    readonly data: CrownIn,
    private still: boolean,
    private on: Hooks,
    tall: boolean,
    grow: boolean,
  ) {
    this.ctx = canvas.getContext("2d")!;
    this.n = data.inquiries.length;
    this.ties = tiesOf(data);
    this.tall = tall;
    this.first = this.crown = tall ? data.tall : data.home;
    this.family = getComputedStyle(canvas).fontFamily;
    this.dress();
    this.seeds = data.inquiries.map((q) => chance(q.id)());
    const sizes = data.inquiries.map((q) => 1.1 + q.size * 0.55);
    const total = sizes.reduce((s, a) => s + a, 0);
    this.roomy = Float64Array.from(sizes, (a) => Math.sqrt(a / total) * 0.95);
    this.needy = new Set(this.ties.filter((t) => t.need).map((t) => t.to * 4096 + t.from));
    this.load = new Float64Array(this.n);
    this.light = new Float64Array(this.n).fill(1);
    this.X = new Float64Array(this.n);
    this.Y = new Float64Array(this.n);
    this.names = data.subjects.map(() => ({ x: 0, y: 0 }));
    this.grown = grow && !still ? 0 : 1;
    this.resize(true);
    this.place(this.crown);
    this.rank();
    this.shape();
    this.view = this.home();
    this.listen();
    this.seen = new ResizeObserver(() => this.resize());
    this.seen.observe(canvas);
    this.wake();
  }

  destroy() {
    cancelAnimationFrame(this.raf);
    this.stop.abort();
    this.seen.disconnect();
  }

  // ── Places ─────────────────────────────────────────────────────────────────────────────────

  private place(c: Crown) {
    const [a, b] = this.stretch;
    for (let i = 0; i < this.n; i++) (this.X[i] = c.x[i] * a), (this.Y[i] = c.y[i] * b);
    this.names = c.names.map((p) => ({ x: (p?.x ?? 0) * a, y: (p?.y ?? 0) * b }));
  }

  private resize(first = false) {
    const r = this.canvas.getBoundingClientRect();
    if (!r.width || !r.height) return;
    const was = first ? null : { home: this.home(), view: this.view };
    this.w = r.width;
    this.h = r.height;
    this.dpr = Math.min(window.devicePixelRatio || 1, 2);
    this.canvas.width = Math.round(this.w * this.dpr);
    this.canvas.height = Math.round(this.h * this.dpr);
    // The disc leans toward the shape of the window.
    const free = clamp((this.w - 40) / (this.h - 130), 0.52, 1.75);
    const stretch: [number, number] = [Math.sqrt(free), 1 / Math.sqrt(free)];
    if (first) return void (this.stretch = stretch);
    if (Math.abs(stretch[0] / this.stretch[0] - 1) > 0.02) {
      const [x, y] = [stretch[0] / this.stretch[0], stretch[1] / this.stretch[1]];
      this.view = { ...this.view, x: this.view.x * x, y: this.view.y * y };
      this.stretch = stretch;
      this.place(this.crown);
      this.shape();
    }
    const home = this.home();
    const near = Math.abs(was!.view.k / was!.home.k - 1) < 0.05;
    this.view = near ? home : { ...this.view, k: (was!.view.k * home.k) / was!.home.k };
    this.stir();
  }

  /** The view in which everything between the two corners fills the free part of the window. */
  private fit(x0: number, y0: number, x1: number, y1: number, most = Infinity): View {
    const i = this.inset;
    const k = Math.min((this.w - i.left - i.right) / (x1 - x0), (this.h - i.top - i.bottom) / (y1 - y0), most);
    return this.centred((x0 + x1) / 2, (y0 + y1) / 2, k);
  }
  /** The view in which a point stands in the middle of the free part of the window. */
  private centred(x: number, y: number, k: number): View {
    const i = this.inset;
    return { x: x - (i.left - i.right) / 2 / k, y: y - (i.top - i.bottom) / 2 / k, k };
  }
  home(): View {
    const [a, b] = this.stretch;
    const edge = this.tall ? 1.045 : 1.05;
    return this.fit(-a * edge, -b * edge, a * edge, b * edge);
  }
  /** How much room an inquiry has on the screen. */
  private room(k = this.view.k) {
    return (2 * k) / Math.sqrt(this.n);
  }
  private kFor(room: number) {
    return (room * Math.sqrt(this.n)) / 2;
  }
  private sx = (x: number) => (x - this.view.x) * this.view.k + this.w / 2;
  private sy = (y: number) => (y - this.view.y) * this.view.k + this.h / 2;

  members(p: Pick): number[] {
    const { inquiries, ideas, questions } = this.data;
    if (p.type === "inquiry") return [p.index];
    if (p.type === "idea") return ideas[p.index].steps.map((s) => s.at);
    if (p.type === "question") return questions[p.index].steps.map((s) => s.at);
    return inquiries.flatMap((q, i) => (q[p.type as "subject" | "part"] === p.index ? [i] : []));
  }

  viewOf(p: Pick): View {
    const home = this.home();
    if (p.type === "inquiry") return this.centred(this.X[p.index], this.Y[p.index], Math.max(this.view.k, this.kFor(Math.min(235, this.w * 0.5))));
    if (p.type === "question") return home;
    const own = this.members(p);
    if (!own.length) return home;
    const pad = p.type === "idea" ? 0.1 : 0.06;
    const at = p.type === "subject" ? [this.names[p.index]] : [];
    const xs = [...own.map((i) => this.X[i]), ...at.map((o) => o.x)];
    const ys = [...own.map((i) => this.Y[i]), ...at.map((o) => o.y)];
    const v = this.fit(Math.min(...xs) - pad, Math.min(...ys) - pad, Math.max(...xs) + pad, Math.max(...ys) + pad, this.kFor(p.type === "part" ? 300 : 210));
    return p.type === "idea" && v.k < home.k ? home : v;
  }

  /** What stands beside what, when it changes or moves. */
  private rank() {
    const { parent } = this.crown;
    const { inquiries } = this.data;
    this.load = Float64Array.from(inquiries, (q) => q.size);
    const kids: number[][] = inquiries.map(() => []);
    const roots: number[] = [];
    parent.forEach((p, i) => (p < 0 ? roots : kids[p]).push(i));
    this.order = [];
    const left = [...roots];
    while (left.length) {
      const i = left.pop()!;
      this.order.push(i);
      left.push(...kids[i]);
    }
    for (const i of [...this.order].reverse()) if (parent[i] >= 0) this.load[parent[i]] += this.load[i];
  }

  private dirs = new Float64Array(0);
  private shape() {
    this.turns++;
    const far = Float64Array.from(this.X, (x, i) => Math.hypot(x, this.Y[i]));
    this.outward = [...far.keys()].sort((i, j) => far[i] - far[j]);
    const { parent } = this.crown;
    const { X, Y, n } = this;
    if (this.dirs.length !== n) this.dirs = new Float64Array(n);
    const { inquiries } = this.data;
    for (const i of this.order) {
      const p = parent[i];
      // It begins where the wood that bears it ends.
      const px = p < 0 ? 0 : this.twig[p][0].x;
      const py = p < 0 ? 0 : this.twig[p][0].y;
      const way = Math.hypot(X[i] - px, Y[i] - py) || 1e-6;
      const from = Math.atan2(Y[i] - py, X[i] - px);
      const out = Math.hypot(X[i], Y[i]) < 1e-4 ? -TAU / 4 : Math.atan2(Y[i], X[i]);
      // It leaves along the way of what bears it, and ends more outward than it began.
      const dir = turn(from, out, 0.45) + (this.seeds[i] - 0.5) * 0.7;
      this.dirs[i] = dir;
      const size = inquiries[i].size;
      const room = this.roomy[i];
      const half = room * (size > 1 ? 0.62 : 0.3);
      const bx = X[i] - Math.cos(dir) * half;
      const by = Y[i] - Math.sin(dir) * half;
      const lead = p < 0 ? from + (this.seeds[i] - 0.5) * 0.5 : turn(this.dirs[p], from, 0.62);
      const reach = way * 0.4;
      this.wood[i] = {
        c: [{ x: px, y: py }, { x: px + Math.cos(lead) * reach, y: py + Math.sin(lead) * reach }, { x: bx - Math.cos(dir) * reach * 0.8, y: by - Math.sin(dir) * reach * 0.8 }, { x: bx, y: by }],
        w0: Math.sqrt(this.load[i]) * 0.72 + 0.35,
        w1: this.load[i] > size ? Math.sqrt(this.load[i]) * 0.66 + 0.3 : 0.9,
        stem: p < 0 || this.middle !== null || this.needy.has(i * 4096 + p),
      };
      // The shoot, and its leaves in turn to either side.
      const bend = (this.seeds[i] - 0.5) * room * 0.5;
      const tx = X[i] + Math.cos(dir) * half * 0.55;
      const ty = Y[i] + Math.sin(dir) * half * 0.55;
      const mx = X[i] - Math.sin(dir) * bend;
      const my = Y[i] + Math.cos(dir) * bend;
      const twig: Cubic = [{ x: bx, y: by }, { x: bx + Math.cos(dir) * half * 0.55, y: by + Math.sin(dir) * half * 0.55 }, { x: lerp(tx, mx, 0.5), y: lerp(ty, my, 0.5) }, { x: tx, y: ty }];
      this.twig[i] = twig;
      const lot = chance(inquiries[i].id);
      const long = room * (size > 6 ? 0.66 : size > 3 ? 0.74 : 0.86);
      this.leaves[i] = inquiries[i].readings.map((_, j) => {
        const lastOne = j === size - 1;
        const t = size === 1 ? 1 : 0.12 + (0.88 * j) / (size - 1);
        const at = onCubic(twig, t);
        const d = tangent(twig, Math.min(t, 0.99));
        const side = j % 2 ? 1 : -1;
        const angle = Math.atan2(d.y, d.x) + (lastOne ? (lot() - 0.5) * 0.3 : side * (0.86 + lot() * 0.35));
        return { x: at.x, y: at.y, angle, long: long * (0.88 + lot() * 0.24) };
      });
    }
  }

  // ── What is asked of it ────────────────────────────────────────────────────────────────────

  pick(p: Pick | null, go = true) {
    const same = samePick(this.picked, p);
    this.picked = p;
    if (p && go) this.flyTo(this.viewOf(p));
    if (!same) this.stir();
  }

  /** Turns the crown: puts an inquiry in the middle and everything else as far away as its links are long. */
  around(root: number | null, now = false) {
    if (root === this.middle) return;
    const { inquiries: units, subjects } = this.data;
    const { ties } = this;
    this.middle = root;
    this.crown = root === null ? this.first : layCrown({ units, ties, subjects: subjects.length, clearings: subjects.map((s) => clearing(s.title, this.tall)), around: { root, was: this.first } });
    this.morph = now || this.still ? null : { x: this.X.slice(), y: this.Y.slice(), names: this.names, t: 0 };
    this.rank();
    if (!this.morph) this.place(this.crown);
    this.shape();
    this.on.onMiddle(root);
    this.stir();
  }

  flyTo(v: View) {
    this.push = { x: 0, y: 0 };
    if (this.still) {
      this.view = v;
      this.flight = null;
    } else {
      const f = fly(this.view, v, Math.min(this.w, this.h));
      this.flight = f.length < 0.004 ? null : { f, t: 0, ms: clamp(f.length * 620, 320, 1500) };
      if (!this.flight) this.view = v;
    }
    this.stir();
  }
  jump(v: View) {
    this.view = v;
    this.flight = null;
    this.stir();
  }

  toLevel(l: Distance) {
    if (l === "subjects") return this.flyTo(this.home());
    const own = this.picked && this.picked.type !== "question" ? this.members(this.picked) : [];
    let x = this.view.x + (this.inset.left - this.inset.right) / 2 / this.view.k;
    let y = this.view.y + (this.inset.top - this.inset.bottom) / 2 / this.view.k;
    if (own.length) (x = own.reduce((s, i) => s + this.X[i], 0) / own.length), (y = own.reduce((s, i) => s + this.Y[i], 0) / own.length);
    // Not into a gap between two inquiries.
    const i = this.nearest(x, y);
    this.flyTo(this.centred(this.X[i], this.Y[i], this.kFor({ inquiries: 215, readings: 520 }[l])));
  }

  private nearest(x: number, y: number) {
    let best = 0;
    let least = Infinity;
    for (let i = 0; i < this.n; i++) {
      const d = Math.hypot(this.X[i] - x, this.Y[i] - y);
      if (d < least) (least = d), (best = i);
    }
    return best;
  }

  /** The view, from the nearest inquiry: so it is the same place after the library has grown. */
  where(): string | null {
    const home = this.home();
    const v = this.view;
    if (Math.abs(Math.log(v.k / home.k)) < 0.04 && Math.hypot(v.x - home.x, v.y - home.y) * v.k < 24) return null;
    const i = this.nearest(v.x, v.y);
    const round = (a: number, d: number) => Number(a.toFixed(d));
    return [this.data.inquiries[i].id, round((v.x - this.X[i]) * 1000, 0), round((v.y - this.Y[i]) * 1000, 0), round(v.k / home.k, 2)].join("_");
  }
  viewAt(where: string): View | null {
    const [id, x, y, z] = where.split("_");
    const i = this.data.inquiries.findIndex((q) => q.id === id);
    const n = [x, y, z].map(Number);
    if (i < 0 || !n.every(Number.isFinite)) return null;
    return { x: this.X[i] + n[0] / 1000, y: this.Y[i] + n[1] / 1000, k: this.home().k * clamp(n[2], 0.5, 60) };
  }

  /** For writing on the crown: the places of all inquiries on the screen, and how large what is written stands there. */
  anchors() {
    return this.data.inquiries.map((q, i) => ({ key: q.id, quote: nameOf(q), x: this.sx(this.X[i]), y: this.sy(this.Y[i]) }));
  }
  scale() {
    return this.room() / 600;
  }

  /** To the nearest inquiry in a direction. */
  step(dx: number, dy: number) {
    const from = this.picked?.type === "inquiry" ? this.picked.index : this.nearest(this.view.x, this.view.y);
    let best = -1;
    let least = Infinity;
    if (this.picked?.type !== "inquiry") best = from;
    else
      for (let i = 0; i < this.n; i++) {
        const x = this.X[i] - this.X[from];
        const y = this.Y[i] - this.Y[from];
        const along = x * dx + y * dy;
        const off = Math.abs(x * dy) + Math.abs(y * dx);
        if (i !== from && along > 0 && off < along * 1.6 && along + off * 1.7 < least) (least = along + off * 1.7), (best = i);
      }
    if (best >= 0) this.on.onPick({ type: "inquiry", index: best });
  }

  zoom(by: number, x = this.w / 2, y = this.h / 2) {
    const v = this.view;
    const k = clamp(v.k * by, this.home().k * 0.7, this.kFor(1100));
    const u = v.x + (x - this.w / 2) / v.k;
    const t = v.y + (y - this.h / 2) / v.k;
    this.view = this.held({ x: u - (x - this.w / 2) / k, y: t - (y - this.h / 2) / k, k });
    this.flight = null;
    this.stir();
  }
  private held(v: View): View {
    const [a, b] = this.stretch;
    return { x: clamp(v.x, -a * 1.1, a * 1.1), y: clamp(v.y, -b * 1.1, b * 1.1), k: v.k };
  }

  // ── Pointer ────────────────────────────────────────────────────────────────────────────────

  private listen() {
    const { canvas } = this;
    const o = { signal: this.stop.signal };
    const at = (e: MouseEvent) => {
      const r = canvas.getBoundingClientRect();
      return { x: e.clientX - r.left, y: e.clientY - r.top };
    };
    canvas.addEventListener("wheel", (e) => {
      e.preventDefault();
      const p = at(e);
      const step = e.deltaMode ? e.deltaY * 18 : e.deltaY;
      this.zoom(Math.exp(-clamp(step, -120, 120) * (e.ctrlKey ? 0.011 : 0.0024)), p.x, p.y);
    }, { ...o, passive: false });
    canvas.addEventListener("pointerdown", (e) => {
      if (e.button) return;
      canvas.setPointerCapture(e.pointerId);
      const p = at(e);
      this.pointers.set(e.pointerId, p);
      this.push = { x: 0, y: 0 };
      this.press = this.pointers.size === 1 ? { ...p, at: e.timeStamp, moved: false } : null;
      if (this.flight) this.flight = null;
    }, o);
    canvas.addEventListener("pointermove", (e) => {
      const p = at(e);
      const was = this.pointers.get(e.pointerId);
      if (!was) return void (e.pointerType === "mouse" && this.point(p.x, p.y));
      const others = [...this.pointers].filter(([id]) => id !== e.pointerId).map(([, q]) => q);
      this.pointers.set(e.pointerId, p);
      if (others.length) {
        const o1 = others[0];
        const d0 = Math.hypot(was.x - o1.x, was.y - o1.y);
        const d1 = Math.hypot(p.x - o1.x, p.y - o1.y);
        this.drag((p.x - was.x) / 2, (p.y - was.y) / 2);
        if (d0 > 8) this.zoom(d1 / d0, (p.x + o1.x) / 2, (p.y + o1.y) / 2);
        return;
      }
      if (this.press && !this.press.moved && Math.hypot(p.x - this.press.x, p.y - this.press.y) < 5) return;
      if (this.press) this.press.moved = true;
      canvas.style.cursor = "grabbing";
      this.drag(p.x - was.x, p.y - was.y);
      this.push = { x: lerp(this.push.x, p.x - was.x, 0.4), y: lerp(this.push.y, p.y - was.y, 0.4) };
    }, o);
    const up = (e: PointerEvent) => {
      if (!this.pointers.delete(e.pointerId)) return;
      const press = this.press;
      this.press = null;
      canvas.style.cursor = "";
      if (e.type === "pointerup" && press && !press.moved) this.click(press.x, press.y, e.metaKey || e.ctrlKey, e.pointerType !== "mouse");
      if (this.still || !press?.moved) this.push = { x: 0, y: 0 };
      this.stir();
    };
    canvas.addEventListener("pointerup", up, o);
    canvas.addEventListener("pointercancel", up, o);
    canvas.addEventListener("pointerleave", () => this.hover && ((this.hover = null), this.wake()), o);
  }

  private drag(dx: number, dy: number) {
    this.view = this.held({ ...this.view, x: this.view.x - dx / this.view.k, y: this.view.y - dy / this.view.k });
    this.stir();
  }

  /** What is under a point: words first, then a leaf, then the inquiry whose room it is. */
  private under(x: number, y: number, wide = 0): { pick: Pick | null; reading: [number, number] | null } {
    for (const t of this.told) {
      if (t.alpha < 0.3 || (!t.pick && !t.reading)) continue;
      const left = t.align === "center" ? t.x - t.width / 2 : t.align === "right" ? t.x - t.width : t.x;
      if (x > left - 6 - wide && x < left + t.width + 6 + wide && y > t.y - t.size - wide && y < t.y + (t.lines.length - 1) * t.size * 1.2 + t.size * 0.4 + wide) return { pick: t.pick, reading: t.reading ?? null };
    }
    const u = this.view.x + (x - this.w / 2) / this.view.k;
    const v = this.view.y + (y - this.h / 2) / this.view.k;
    const i = this.nearest(u, v);
    const d = Math.hypot(this.X[i] - u, this.Y[i] - v);
    if (d > Math.max(this.roomy[i] * 1.15, (9 + wide) / this.view.k)) return { pick: null, reading: null };
    if (this.room() > INQUIRIES) {
      let best = -1;
      let least = Infinity;
      const small = this.small();
      this.leaves[i].forEach((l, j) => {
        const cx = l.x + Math.cos(l.angle) * l.long * small * 0.55;
        const cy = l.y + Math.sin(l.angle) * l.long * small * 0.55;
        const far = Math.hypot(cx - u, cy - v);
        if (far < least) (least = far), (best = j);
      });
      if (best >= 0 && least < this.leaves[i][best].long * small * 0.5) return { pick: { type: "inquiry", index: i }, reading: [i, best] };
    }
    return { pick: { type: "inquiry", index: i }, reading: null };
  }

  private point(x: number, y: number) {
    const { pick, reading } = this.under(x, y);
    const hover = pick?.type === "inquiry" ? { inquiry: pick.index, reading: reading ? reading[1] : -1 } : null;
    this.canvas.style.cursor = pick ? "pointer" : "";
    if (hover?.inquiry === this.hover?.inquiry && hover?.reading === this.hover?.reading) return;
    this.hover = hover;
    this.wake();
  }

  private click(x: number, y: number, newTab: boolean, touch: boolean) {
    const { pick, reading } = this.under(x, y, touch ? 8 : 0);
    if (reading && this.room() > INQUIRIES) {
      const r = this.data.inquiries[reading[0]].readings[reading[1]];
      // A leaf opens once one can tell which it is: its words stand there, or it was pointed at.
      if (r.href && (!touch || this.room() > READINGS * 0.7)) return this.on.open(r.href, newTab);
    }
    this.on.onPick(pick);
  }

  // ── The clock ──────────────────────────────────────────────────────────────────────────────

  private stir() {
    this.settled = false;
    this.wake();
  }
  wake() {
    if (!this.raf) {
      this.last = 0;
      this.raf = requestAnimationFrame(this.tick);
    }
  }

  private tick = (now: number) => {
    this.raf = 0;
    const dt = this.last ? Math.min(48, now - this.last) : 16;
    this.last = now;
    let more = false;
    if (this.flight) {
      const f = this.flight;
      f.t = Math.min(1, f.t + dt / f.ms);
      this.view = f.f.at(smooth(f.t));
      if (f.t >= 1) this.flight = null;
      more = true;
    } else if (!this.pointers.size && Math.hypot(this.push.x, this.push.y) > 0.3) {
      this.view = this.held({ ...this.view, x: this.view.x - this.push.x / this.view.k, y: this.view.y - this.push.y / this.view.k });
      const slow = Math.exp(-dt / 210);
      this.push = { x: this.push.x * slow, y: this.push.y * slow };
      more = true;
    }
    if (this.morph) {
      const m = this.morph;
      m.t = Math.min(1, m.t + dt / 1300);
      this.place(this.crown);
      if (m.t < 1) {
        for (let i = 0; i < this.n; i++) {
          // Not all at once: what is nearer the middle arrives first.
          const e = smooth((m.t - 0.3 * Math.min(1, Math.hypot(this.X[i], this.Y[i]))) / 0.7);
          this.X[i] = lerp(m.x[i], this.X[i], e);
          this.Y[i] = lerp(m.y[i], this.Y[i], e);
        }
        this.names = this.names.map((p, s) => ({ x: lerp(m.names[s].x, p.x, smooth(m.t)), y: lerp(m.names[s].y, p.y, smooth(m.t)) }));
        more = true;
      } else this.morph = null;
      this.shape();
    }
    if (this.grown < 1) {
      this.grown = Math.min(1, this.grown + dt / 1700);
      more = true;
    }
    if (this.draw(dt)) more = true;
    this.onFrame?.();
    const level = this.levelNow();
    if (level !== this.level) this.on.onLevel((this.level = level));
    if (more) this.raf ||= requestAnimationFrame(this.tick);
    else if (!this.settled && !this.pointers.size) {
      this.settled = true;
      this.on.onSettle();
    }
  };

  private levelNow(): Distance {
    const r = this.room();
    return r > READINGS ? "readings" : r > INQUIRIES ? "inquiries" : "subjects";
  }

  // ── Drawing ────────────────────────────────────────────────────────────────────────────────

  /** How brightly each one stands, and which threads are drawn. */
  private lit(): { on: Set<number> | null; rest: number; centre: number } {
    const p = this.picked;
    const own = p ? new Set(this.members(p)) : null;
    if (p?.type === "inquiry" || (!p && this.hover)) {
      const i = p?.type === "inquiry" ? p.index : this.hover!.inquiry;
      const on = new Set([i]);
      for (const t of this.ties) if (t.from === i || t.to === i) on.add(t.from).add(t.to);
      return { on, rest: p ? 0.2 : 0.5, centre: i };
    }
    return { on: own, rest: p?.type === "subject" || p?.type === "part" ? 0.34 : 0.22, centre: -1 };
  }

  /**
   * Draws a frame; true if something still fades. A plant is thousands of strokes, which a weak phone cannot draw anew
   * sixty times a second. So what has not changed since the last frame is kept as a picture (`Kept`), and only the rest
   * is drawn: while the crown grows, its edge; while it is dragged, the strip that comes into view.
   */
  private draw(dt: number): boolean {
    const { ctx, w, h } = this;
    ctx.setTransform(this.dpr, 0, 0, this.dpr, 0, 0);
    ctx.clearRect(0, 0, w, h);
    ctx.lineCap = ctx.lineJoin = "round";
    const { on, rest, centre } = this.lit();
    const speed = this.still ? 1 : 1 - Math.exp(-dt / 90);
    let fading = false;
    const go = (from: number, to: number) => {
      if (Math.abs(to - from) < 0.012) return to;
      fading = true;
      return lerp(from, to, speed);
    };
    for (let i = 0; i < this.n; i++) this.light[i] = go(this.light[i], !on || on.has(i) ? 1 : rest);
    const plain = !fading && !on;
    if (!plain) this.growing = null;
    if ((this.grown < 1 || this.growing) && plain) this.drawGrowing();
    else if (this.grown < 1 || fading || this.flight || this.morph) this.drawPlant(centre);
    else this.drawKept(centre);
    if (this.drawWords(centre, this.view.k / this.home().k, go, on)) fading = true;
    return fading;
  }

  /** What the picture of the plant depends on, but for where the view stands. */
  private looks() {
    const { hover, picked: p, view, w, h, dpr, turns, middle } = this;
    return [view.k, w, h, dpr, turns, middle, hover?.inquiry, hover?.reading, p?.type, p?.index].join();
  }
  /** Lets `f` draw on another canvas, as from a view. */
  private onto(ctx: CanvasRenderingContext2D, view: View, f: () => void) {
    const was = { ctx: this.ctx, view: this.view };
    this.ctx = ctx;
    this.view = view;
    f();
    this.ctx = was.ctx;
    this.view = was.view;
  }
  private sheet() {
    const canvas = document.createElement("canvas");
    canvas.width = this.canvas.width;
    canvas.height = this.canvas.height;
    const ctx = canvas.getContext("2d")!;
    ctx.setTransform(this.dpr, 0, 0, this.dpr, 0, 0);
    ctx.lineCap = ctx.lineJoin = "round";
    return ctx;
  }
  /** Lays a sheet on what is there, pixel on pixel. */
  private lay(sheet: CanvasRenderingContext2D) {
    this.ctx.save();
    this.ctx.setTransform(1, 0, 0, 1, 0, 0);
    this.ctx.drawImage(sheet.canvas, 0, 0);
    this.ctx.restore();
  }

  private drawKept(centre: number) {
    const looks = this.looks();
    const { width, height } = this.canvas;
    const q = this.view.k * this.dpr;
    let kept = this.kept;
    // By how many whole pixels the picture has moved.
    const x = kept ? Math.round((kept.view.x - this.view.x) * q) : 0;
    const y = kept ? Math.round((kept.view.y - this.view.y) * q) : 0;
    if (kept?.looks !== looks || Math.abs(x) > width / 2 || Math.abs(y) > height / 2) {
      const { ctx } = kept && kept.ctx.canvas.width === width && kept.ctx.canvas.height === height ? kept : { ctx: this.sheet() };
      this.kept = kept = { ctx, looks, view: this.view };
      this.onto(ctx, this.view, () => {
        ctx.setTransform(this.dpr, 0, 0, this.dpr, 0, 0);
        ctx.clearRect(0, 0, this.w, this.h);
        this.drawPlant(centre);
      });
    } else if (x || y) {
      const { ctx } = kept;
      kept.view = { ...kept.view, x: kept.view.x - x / q, y: kept.view.y - y / q };
      ctx.save();
      ctx.setTransform(1, 0, 0, 1, 0, 0);
      ctx.globalCompositeOperation = "copy";
      ctx.drawImage(ctx.canvas, x, y);
      ctx.restore();
      const strips = [
        { x: x > 0 ? 0 : width + x, y: 0, w: Math.abs(x), h: height },
        { x: 0, y: y > 0 ? 0 : height + y, w: width, h: Math.abs(y) },
      ];
      for (const s of strips) {
        if (!s.w || !s.h) continue;
        const strip: Box = [s.x / this.dpr, s.y / this.dpr, (s.x + s.w) / this.dpr, (s.y + s.h) / this.dpr];
        ctx.save();
        ctx.beginPath();
        ctx.rect(strip[0], strip[1], strip[2] - strip[0], strip[3] - strip[1]);
        ctx.clip();
        ctx.clearRect(0, 0, this.w, this.h);
        this.onto(ctx, kept.view, () => this.drawPlant(centre, strip));
        ctx.restore();
      }
    }
    this.lay(kept.ctx);
  }

  /** How far out the crown has grown, and how far one inquiry in it. */
  private grownTo() {
    return this.grown >= 1 ? Infinity : Math.max(...this.stretch) * 1.15 * smooth(this.grown);
  }
  private grownAt(i: number, reach: number) {
    return smooth((reach - Math.hypot(this.X[i], this.Y[i])) / 0.22);
  }

  /** The crown grows from the middle outwards. What stands is kept on two sheets, since all leaves lie over all wood. */
  private drawGrowing() {
    const reach = this.grownTo();
    const { zoom, thick, small, fine } = this.sizes();
    const looks = this.looks();
    let g = this.growing;
    // Nobody moves it, as a rule. If somebody does, it begins two new sheets.
    if (g?.looks !== looks || g.view !== this.view) this.growing = g = { wood: this.sheet(), leaves: this.sheet(), looks, view: this.view, done: 0 };
    const from = g.done;
    while (g.done < this.n && this.grownAt(this.outward[g.done], reach) >= 1) g.done++;
    const fresh = this.outward.slice(from, g.done);
    this.onto(g.wood, this.view, () => fresh.forEach((i) => this.drawWood(i, 1, thick)));
    this.onto(g.leaves, this.view, () => fresh.forEach((i) => this.drawLeaves(i, 1, zoom, small, fine)));
    const edge = this.outward.slice(g.done).filter((i) => this.grownAt(i, reach) > 0);
    this.drawRings(zoom, reach);
    this.lay(g.wood);
    for (const i of edge) this.drawWood(i, this.grownAt(i, reach), thick);
    this.lay(g.leaves);
    for (const i of edge) this.drawLeaves(i, this.grownAt(i, reach), zoom, small, fine);
    this.drawMiddle(zoom);
    if (this.grown < 1) return;
    // It is all there: this frame is the picture from now on.
    this.growing = null;
    const ctx = this.sheet();
    const shown = this.ctx;
    this.onto(ctx, this.view, () => this.lay(shown));
    this.kept = { ctx, looks, view: this.view };
  }

  /** How large things stand at this height. Wood and leaves grow more slowly than the picture, which leaves room for words. */
  private sizes() {
    const zoom = this.view.k / this.home().k;
    return { zoom, thick: 0.92 * (this.home().k / 480) ** 0.5 * zoom ** 0.42, small: this.small(zoom), fine: this.room() > 95 };
  }

  /** Everything but the words, or what of it lies in a box. */
  private drawPlant(centre: number, box?: Box) {
    const { zoom, thick, small, fine } = this.sizes();
    const reach = this.grownTo();
    const there = this.outward.filter((i) => this.grownAt(i, reach) > 0);
    this.drawRings(zoom, reach);
    for (const i of there) this.drawWood(i, this.grownAt(i, reach), thick, box);
    if (centre >= 0) this.drawTies(centre, zoom);
    for (const i of there) this.drawLeaves(i, this.grownAt(i, reach), zoom, small, fine, box);
    this.drawMiddle(zoom);
    if (this.picked?.type === "idea") this.drawIdea(this.picked.index, zoom);
    if (this.picked?.type === "question") this.drawRays(this.picked.index, zoom);
  }

  /** Rings of growth: the nearer the middle, the less it rests on. */
  private drawRings(zoom: number, reach: number) {
    const { ctx } = this;
    const [a, b] = this.stretch;
    for (let r = 1; r <= 8; r++) {
      const at = Math.sqrt(r / 8) * 1.03;
      if (at > reach) break;
      ctx.beginPath();
      for (let s = 0; s <= 120; s++) {
        const o = (s / 120) * TAU;
        const e = at * (1 + 0.011 * Math.sin(3 * o + r * 1.9) + 0.008 * Math.sin(7 * o - r * 2.6) + 0.004 * Math.sin(13 * o + r));
        ctx.lineTo(this.sx(Math.cos(o) * e * a), this.sy(Math.sin(o) * e * b));
      }
      ctx.lineWidth = r === 8 ? 1 : 0.7;
      ctx.strokeStyle = css(this.c.canopy, (r === 8 ? 0.16 : 0.1) * clamp(1.5 - zoom * 0.12, 0.4, 1));
      ctx.stroke();
    }
  }

  private drawWood(i: number, grown: number, thick: number, [x0, y0, x1, y1]: Box = [0, 0, this.w, this.h]) {
    const { c: line, w0, w1, stem } = this.wood[i];
    const p = line.map((o) => ({ x: this.sx(o.x), y: this.sy(o.y) })) as Cubic;
    // Half its width, and more.
    const pad = w0 * thick;
    if (Math.max(p[0].x, p[1].x, p[2].x, p[3].x) < x0 - pad || Math.min(p[0].x, p[1].x, p[2].x, p[3].x) > x1 + pad || Math.max(p[0].y, p[1].y, p[2].y, p[3].y) < y0 - pad || Math.min(p[0].y, p[1].y, p[2].y, p[3].y) > y1 + pad) return;
    this.ctx.fillStyle = css(mix(this.hue[i], this.c.moss, 0.55), (stem ? 0.62 : 0.34) * this.light[i]);
    this.taper(p, w0 * thick * (stem ? 1 : 0.6), w1 * thick * (stem ? 1 : 0.6), grown);
  }

  private drawLeaves(i: number, grown: number, zoom: number, small: number, fine: boolean, [x0, y0, x1, y1]: Box = [0, 0, this.w, this.h]) {
    const { ctx, c } = this;
    const r = this.roomy[i] * 1.8 * this.view.k;
    const x = this.sx(this.X[i]);
    const y = this.sy(this.Y[i]);
    if (x < x0 - r || x > x1 + r || y < y0 - r || y > y1 + r) return;
    const light = this.light[i];
    const line = this.twig[i].map((o) => ({ x: this.sx(o.x), y: this.sy(o.y) })) as Cubic;
    ctx.strokeStyle = css(mix(this.hue[i], c.moss, 0.4), 0.75 * light);
    ctx.lineWidth = clamp(0.9 * zoom ** 0.5, 0.8, 3.4);
    ctx.beginPath();
    ctx.moveTo(line[0].x, line[0].y);
    ctx.bezierCurveTo(line[1].x, line[1].y, line[2].x, line[2].y, line[3].x, line[3].y);
    ctx.stroke();
    const readings = this.data.inquiries[i].readings;
    const pointed = this.hover?.inquiry === i ? this.hover.reading : -1;
    this.leaves[i].forEach((l, j) => {
      const { state } = readings[j];
      const s = this.view.k * this.dpr * l.long * small * grown * (pointed === j ? 1.08 : 1);
      const cos = Math.cos(l.angle + TAU / 4);
      const sin = Math.sin(l.angle + TAU / 4);
      ctx.setTransform(s * cos * 0.96, s * sin * 0.96, -s * sin, s * cos, this.sx(l.x) * this.dpr, this.sy(l.y) * this.dpr);
      const px = this.dpr / s;
      if (state === "planned") {
        ctx.fillStyle = css(mix(c.white, this.pale[i], pointed === j ? 0.75 : 0.36), 0.92 * light);
        ctx.fill(this.leaf);
        ctx.strokeStyle = css(this.hue[i], 0.5 * light);
        ctx.lineWidth = 0.85 * px;
        ctx.stroke(this.leaf);
      } else {
        const full = state === "written";
        ctx.fillStyle = css(full ? this.hue[i] : this.pale[i], (pointed === j ? 1 : 0.9) * light);
        ctx.fill(this.leaf);
        if (full) {
          ctx.fillStyle = css(c.deep, 0.3 * light);
          ctx.fill(this.shade);
        } else {
          ctx.strokeStyle = css(this.hue[i], 0.75 * light);
          ctx.lineWidth = 0.9 * px;
          ctx.stroke(this.leaf);
        }
      }
      if (fine) {
        ctx.strokeStyle = css(state === "written" ? c.tint : this.hue[i], (state === "written" ? 0.6 : 0.35) * light);
        ctx.lineWidth = clamp(s / this.dpr / 60, 0.6, 1.6) * px;
        ctx.stroke(this.veins);
      }
    });
    ctx.setTransform(this.dpr, 0, 0, this.dpr, 0, 0);
  }

  private small(zoom = this.view.k / this.home().k) {
    return clamp(1.12 * zoom ** -0.3, 0.42, 1.12);
  }

  /** The leaves of an inquiry on the screen: the box they fill, and a circle round it. */
  private extent(i: number, only = -1) {
    const small = this.small() * 0.94;
    let [x0, y0, x1, y1] = [Infinity, Infinity, -Infinity, -Infinity];
    for (const l of only < 0 ? this.leaves[i] : [this.leaves[i][only]])
      for (const long of [0, l.long * small]) {
        const x = this.sx(l.x + Math.cos(l.angle) * long);
        const y = this.sy(l.y + Math.sin(l.angle) * long);
        (x0 = Math.min(x0, x)), (x1 = Math.max(x1, x)), (y0 = Math.min(y0, y)), (y1 = Math.max(y1, y));
      }
    return { x0, y0, x1, y1, x: (x0 + x1) / 2, y: (y0 + y1) / 2, r: Math.max(x1 - x0, y1 - y0) / 2 };
  }

  private taper(p: Cubic, w0: number, w1: number, to = 1) {
    const { ctx } = this;
    const steps = clamp(Math.ceil(Math.hypot(p[3].x - p[0].x, p[3].y - p[0].y) / 16), 6, 40);
    const back: number[] = [];
    ctx.beginPath();
    for (let i = 0; i <= steps; i++) {
      const t = (i / steps) * to;
      const o = onCubic(p, t);
      const d = tangent(p, clamp(t, 0.001, 0.999));
      const half = lerp(w0, w1, Math.sqrt(t)) / 2;
      ctx.lineTo(o.x + d.y * half, o.y - d.x * half);
      back.push(o.x - d.y * half, o.y + d.x * half);
    }
    // A round end.
    const [ex, ey] = [back[2 * steps], back[2 * steps + 1]];
    const end = onCubic(p, to);
    ctx.arc(end.x, end.y, Math.hypot(end.x - ex, end.y - ey), Math.atan2(end.y - ey, end.x - ex), Math.atan2(ey - end.y, ex - end.x), false);
    for (let i = steps; i >= 0; i--) ctx.lineTo(back[2 * i], back[2 * i + 1]);
    ctx.closePath();
    ctx.fill();
  }

  /** What one inquiry rests on, thick where it arrives, and what goes on from it. A comparison is dotted. */
  private drawTies(i: number, zoom: number) {
    const { ctx, c } = this;
    const own = this.ties.filter((t) => t.from === i || t.to === i);
    // Where many meet, each is lighter.
    const strong = (this.picked ? 1 : 0.6) * clamp(3.4 / Math.sqrt(own.length), 0.45, 1);
    for (const t of own) {
      const [x0, y0, x1, y1] = [this.sx(this.X[t.from]), this.sy(this.Y[t.from]), this.sx(this.X[t.to]), this.sy(this.Y[t.to])];
      const [mx, my] = [this.sx(0), this.sy(0)];
      // Bowed a little toward the middle.
      const bow = 0.16;
      const p: Cubic = [{ x: x0, y: y0 }, { x: lerp(lerp(x0, x1, 0.33), mx, bow), y: lerp(lerp(y0, y1, 0.33), my, bow) }, { x: lerp(lerp(x0, x1, 0.67), mx, bow), y: lerp(lerp(y0, y1, 0.67), my, bow) }, { x: x1, y: y1 }];
      const under = t.to === i;
      const colour = under ? c.deep : c.moss;
      const size = clamp(zoom ** 0.4, 1, 2);
      if (t.need) {
        ctx.fillStyle = css(colour, 0.78 * strong);
        this.taper(p, 0.7 * size, clamp(1.2 + Math.sqrt(t.weight) * 0.6, 1.4, 4) * size);
      } else {
        ctx.strokeStyle = css(colour, 0.7 * strong);
        ctx.lineWidth = 1.3 * size;
        ctx.setLineDash([0.4, 5]);
        ctx.beginPath();
        ctx.moveTo(p[0].x, p[0].y);
        ctx.bezierCurveTo(p[1].x, p[1].y, p[2].x, p[2].y, p[3].x, p[3].y);
        ctx.stroke();
        ctx.setLineDash([]);
      }
    }
    ctx.strokeStyle = css(c.deep, this.picked ? 0.8 : 0.4);
    ctx.lineWidth = 1.2;
    ctx.beginPath();
    ctx.arc(this.extent(i).x, this.extent(i).y, this.extent(i).r + 9, 0, TAU);
    ctx.stroke();
  }

  /** The seed in the middle, as in the mark; or a ring of sun round what was put there. */
  private drawMiddle(zoom: number) {
    const { ctx, c } = this;
    const x = this.sx(0);
    const y = this.sy(0);
    const r = clamp(5.2 * zoom ** 0.5, 5, 14);
    if (this.middle === null) {
      ctx.fillStyle = css(c.air);
      ctx.beginPath();
      ctx.arc(x, y, r + 2.5, 0, TAU);
      ctx.fill();
      ctx.fillStyle = css(c.deep);
      ctx.beginPath();
      ctx.arc(x, y, r, 0, TAU);
      ctx.fill();
    } else {
      ctx.strokeStyle = css(c.sun, 0.95);
      ctx.lineWidth = 2.2;
      ctx.beginPath();
      const e = this.extent(this.middle);
      ctx.arc(e.x, e.y, e.r + 9, 0, TAU);
      ctx.stroke();
    }
  }

  private station(x: number, y: number, text: string) {
    const { ctx, c } = this;
    ctx.beginPath();
    ctx.arc(x, y, 9.5, 0, TAU);
    ctx.fillStyle = css(c.air);
    ctx.fill();
    ctx.strokeStyle = css(c.sun);
    ctx.lineWidth = 1.8;
    ctx.stroke();
    ctx.fillStyle = css(c.ink);
    ctx.font = `500 11.5px ${this.family}`;
    ctx.textAlign = "center";
    ctx.fillText(text, x, y + 3.9);
  }

  /** One idea: a thread of sun through the inquiries it visits, in its order. */
  private drawIdea(index: number, zoom: number) {
    const { ctx, c } = this;
    const at = this.data.ideas[index].steps.map((s) => ({ x: this.sx(this.X[s.at]), y: this.sy(this.Y[s.at]) }));
    const line = (width: number, colour: string) => {
      ctx.beginPath();
      ctx.moveTo(at[0].x, at[0].y);
      for (let i = 0; i < at.length - 1; i++) {
        const [a, b, d, e] = [at[i - 1] ?? at[i], at[i], at[i + 1], at[i + 2] ?? at[i + 1]];
        ctx.bezierCurveTo(b.x + (d.x - a.x) / 7, b.y + (d.y - a.y) / 7, d.x - (e.x - b.x) / 7, d.y - (e.y - b.y) / 7, d.x, d.y);
      }
      ctx.lineWidth = width;
      ctx.strokeStyle = colour;
      ctx.stroke();
    };
    const size = clamp(zoom ** 0.3, 1, 1.8);
    line(7 * size, css(c.air, 0.75));
    line(2.6 * size, css(c.sun, 0.95));
    at.forEach((p, i) => this.station(p.x, p.y, String(i + 1)));
  }

  private drawRays(index: number, zoom: number) {
    const { ctx, c } = this;
    const [root, ...through] = this.data.questions[index].steps.map((s) => ({ x: this.sx(this.X[s.at]), y: this.sy(this.Y[s.at]) }));
    for (const p of through) {
      const bend = 0.12;
      const mid = { x: (root.x + p.x) / 2 - (p.y - root.y) * bend, y: (root.y + p.y) / 2 + (p.x - root.x) * bend };
      ctx.strokeStyle = css(c.sun, 0.9);
      ctx.lineWidth = 2.2 * clamp(zoom ** 0.3, 1, 1.8);
      ctx.beginPath();
      ctx.moveTo(root.x, root.y);
      ctx.quadraticCurveTo(mid.x, mid.y, p.x, p.y);
      ctx.stroke();
      ctx.beginPath();
      ctx.arc(p.x, p.y, 4.5, 0, TAU);
      ctx.fillStyle = css(c.sun);
      ctx.fill();
    }
  }

  // ── Words ──────────────────────────────────────────────────────────────────────────────────

  private width(text: string, font: string) {
    const key = font + text;
    let v = this.words.get(key);
    if (v === undefined) {
      this.ctx.font = font;
      this.words.set(key, (v = this.ctx.measureText(text).width));
    }
    return v;
  }
  private wrap(text: string, font: string, most: number, lines: number): string[] {
    const key = `${font}|${most}|${text}`;
    const had = this.wraps.get(key);
    if (had) return had;
    const out = [""];
    for (const word of text.split(" ")) {
      const longer = out.at(-1) ? `${out.at(-1)} ${word}` : word;
      if (!out.at(-1) || this.width(longer, font) <= most) out[out.length - 1] = longer;
      else out.push(word);
    }
    const kept = out.slice(0, lines);
    if (out.length > lines) kept[lines - 1] += " …";
    this.wraps.set(key, kept);
    return kept;
  }
  /** After the typefaces have come. */
  measure() {
    this.words.clear();
    this.wraps.clear();
    this.wake();
  }

  private drawWords(centre: number, zoom: number, go: (from: number, to: number) => number, on: Set<number> | null): boolean {
    const { ctx, c, w, h, data } = this;
    const k = this.view.k;
    const room = this.room();
    const wide = this.w > 720;
    const small = this.small(zoom);
    const next: (Told & { key: string; want: number })[] = [];
    const boxes: [number, number, number, number][] = [];
    const foliage: { i: number; j: number; x0: number; y0: number; x1: number; y1: number }[] = [];
    if (room > INQUIRIES * 0.9)
      for (const i of this.order) {
        const x = this.sx(this.X[i]);
        const y = this.sy(this.Y[i]);
        if (x < -room || x > w + room || y < -room || y > h + room) continue;
        if (room < READINGS * 0.86) foliage.push({ i, j: -1, ...this.extent(i) });
        else this.leaves[i].forEach((_, j) => foliage.push({ i, j, ...this.extent(i, j) }));
      }
    if (this.picked?.type === "idea")
      for (const { at } of data.ideas[this.picked.index].steps) {
        const [x, y] = [this.sx(this.X[at]), this.sy(this.Y[at])];
        boxes.push([x - 9, y - 9, x + 9, y + 9]);
      }
    const say = (key: string, t: { text: string; x: number; y: number; align?: Told["align"]; size: number; italic?: boolean; most?: number; lines?: number; colour: Rgb; pick?: Pick; reading?: [number, number]; want?: number; force?: boolean; others?: { x: number; y: number; align?: Told["align"]; above?: boolean }[]; among?: number; leaf?: number }) => {
      const font = `${t.italic === false ? "" : "italic "}400 ${t.size}px ${this.family}`;
      const lines = t.most ? this.wrap(t.text, font, t.most, t.lines ?? 3) : [t.text];
      const width = Math.max(...lines.map((l) => this.width(l, font)));
      const box = (x: number, y: number, align: Told["align"]): [number, number, number, number] => {
        const left = align === "center" ? x - width / 2 : align === "right" ? x - width : x;
        return [left - 5, y - t.size * 0.85, left + width + 5, y + (lines.length - 1) * t.size * 1.2 + t.size * 0.32];
      };
      let align = t.align ?? "center";
      let { x, y } = t;
      let own = box(x, y, align);
      if (own[2] < 0 || own[0] > w || own[3] < 0 || own[1] > h) return;
      const hits = (o: number[]) => boxes.some((z) => o[0] < z[2] && o[2] > z[0] && o[1] < z[3] && o[3] > z[1]);
      // How many leaves would lie under the words, but for those they belong to.
      const leafy = (o: number[]) => (t.among === undefined ? 0 : foliage.filter((z) => (z.i !== t.among || (t.leaf !== undefined && z.j !== t.leaf)) && o[0] < z.x1 && o[2] > z.x0 && o[1] < z.y1 && o[3] > z.y0).length);
      let free = !hits(own);
      let worst = free ? leafy(own) : Infinity;
      for (const o of t.others ?? []) {
        if (!worst) break;
        const top = o.above ? o.y - (lines.length - 1) * t.size * 1.2 : o.y;
        const at = box(o.x, top, o.align ?? "center");
        const under = hits(at) ? Infinity : leafy(at);
        if (under < worst) (worst = under), (free = true), ({ x } = o), (y = top), (align = o.align ?? "center"), (own = at);
      }
      // The words of a leaf rather wait than lie across others: the list beside the crown has them all.
      if (t.leaf !== undefined && worst > 1) free = false;
      free ||= !!t.force;
      const want = free ? (t.want ?? 1) : 0;
      if (want > 0.05) boxes.push(own);
      next.push({ key, text: t.text, x, y, align, font, size: t.size, lines, width, colour: t.colour, alpha: 0, pick: t.pick ?? null, reading: t.reading, want });
    };
    const lit = (i: number) => !on || on.has(i);
    const ready = this.grown >= 1 && !this.morph;

    // What is pointed at or chosen has its name in any case.
    const put = (i: number, bold: boolean) => {
      const q = data.inquiries[i];
      const size = q.title ? (wide ? 18 : 16) : wide ? 15.5 : 14.5;
      const e = this.extent(i);
      const gap = bold && i === centre ? 14 : 3;
      say(`q${i}`, { text: nameOf(q), x: e.x, y: e.y1 + gap + size, others: [{ x: e.x, y: e.y0 - gap - size * 0.4, above: true }], size, italic: !!q.title, among: i, most: wide ? 210 : 150, lines: 4, colour: bold ? c.deep : q.title ? c.ink : c.ink3, pick: { type: "inquiry", index: i }, force: bold, want: bold || lit(i) ? 1 : 0.4 });
    };
    const first = new Set<number>();
    if (ready) {
      if (this.hover) first.add(this.hover.inquiry);
      if (this.picked?.type === "inquiry") first.add(this.picked.index);
      if (this.middle !== null) first.add(this.middle);
      first.forEach((i) => put(i, true));
      if (this.picked && this.picked.type !== "subject") for (const i of on ?? []) if (!first.has(i) && (room > 48 || this.picked.type !== "inquiry")) first.add(i), put(i, false);
    }

    const near = clamp((room - INQUIRIES) / 60);
    data.subjects.forEach((s, i) => {
      const p = this.names[i];
      if (!p || (!p.x && !p.y)) return;
      const size = clamp(k * (this.tall ? 0.062 : 0.064), 13.5, 46);
      const chosen = this.picked?.type === "subject" && this.picked.index === i;
      const dim = this.picked && !chosen ? (this.picked.type === "subject" ? 0.4 : 0.32) : 1;
      const [x, y] = [this.sx(p.x), this.sy(p.y) + size * 0.3];
      // Every subject keeps its name: where it would touch another one, it moves up or down by a line.
      say(`s${i}`, { text: s.title, x, y, others: [{ x, y: y - size * 1.15 }, { x, y: y + size * 1.15 }], size, colour: mix(c.ink, c.ink5, near), pick: { type: "subject", index: i }, want: ready ? dim * (1 - near * 0.35) : 0, force: false });
    });
    if (ready && room > READINGS * 0.86) {
      const { hover } = this;
      for (const i of this.order) {
        const own = Math.hypot(this.sx(this.X[i]) - w / 2, this.sy(this.Y[i]) - h / 2) < Math.max(w, h);
        if (!own) continue;
        this.leaves[i].forEach((l, j) => {
          const r = data.inquiries[i].readings[j];
          const dx = Math.cos(l.angle);
          const size = wide ? 14.5 : 13.5;
          const x = this.sx(l.x + dx * l.long * small * 1.04);
          const y = this.sy(l.y + Math.sin(l.angle) * l.long * small * 1.04);
          const pointed = hover?.inquiry === i && hover.reading === j;
          const down = Math.sin(l.angle) > 0;
          const over = { x, y: y + (down ? size + 2 : -7), align: "center" as const, above: !down };
          const beside = { x: x + (dx > 0 ? 6 : -6), y: y + (down ? size * 0.6 : 0), align: dx > 0 ? ("left" as const) : ("right" as const) };
          say(`r${i}.${j}`, { text: r.question, ...beside, others: [over, { ...beside, above: true }], among: i, leaf: j, size, italic: false, most: wide ? 168 : 132, lines: 4, colour: pointed ? c.deep : r.state === "written" ? c.ink : c.ink4, reading: [i, j], pick: { type: "inquiry", index: i }, want: lit(i) ? 1 : 0.35, force: pointed });
        });
      }
    } else if (ready && this.hover && this.hover.reading >= 0) {
      const { inquiry: i, reading: j } = this.hover;
      const l = this.leaves[i][j];
      const dx = Math.cos(l.angle);
      say("leaf", { text: data.inquiries[i].readings[j].question, x: this.sx(l.x + dx * l.long * small * 1.05) + (dx > 0 ? 6 : -6), y: this.sy(l.y + Math.sin(l.angle) * l.long * small * 1.05) + 4, align: dx > 0 ? "left" : "right", size: 14.5, italic: false, most: 190, lines: 4, colour: c.deep, force: true });
    }
    if (ready && room > INQUIRIES * 0.94) for (const i of this.order) if (!first.has(i)) put(i, false);
    if (ready && room > PARTS * 0.9 && room < INQUIRIES * 1.5) {
      this.spots ??= data.parts.map((_, t) => this.members({ type: "part", index: t }));
      data.parts.forEach((t, i) => {
        const own = this.spots![i];
        if (!own.length) return;
        const x = own.reduce((s, j) => s + this.X[j], 0) / own.length;
        const y = own.reduce((s, j) => s + this.Y[j], 0) / own.length;
        const size = (wide ? 19 : 16) * (t.page ? 1.12 : 1);
        const chosen = this.picked?.type === "part" && this.picked.index === i;
        say(`t${i}`, { text: t.title, x: this.sx(x), y: this.sy(y) + 6, size, most: wide ? 190 : 130, colour: t.page ? c.deep : c.canopy, pick: { type: "part", index: i }, want: (this.picked && !chosen && !own.some(lit) ? 0.35 : 1) * (1 - near), others: [{ x: this.sx(x), y: this.sy(y) - 22, above: true }, { x: this.sx(x), y: this.sy(y) + 34 }] });
      });
    }

    let fading = false;
    const now = new Map<string, number>();
    const told: Told[] = [];
    for (const t of next) {
      const alpha = go(this.shown.get(t.key) ?? 0, t.want);
      if (alpha !== t.want) fading = true;
      if (alpha <= 0.01) continue;
      now.set(t.key, alpha);
      t.alpha = alpha;
      told.push(t);
      ctx.font = t.font;
      ctx.textAlign = t.align;
      ctx.globalAlpha = alpha;
      ctx.strokeStyle = css(c.air, 0.86);
      ctx.lineWidth = clamp(t.size * 0.3, 4, 8);
      t.lines.forEach((l, i) => ctx.strokeText(l, t.x, t.y + i * t.size * 1.2));
      ctx.fillStyle = css(t.colour);
      t.lines.forEach((l, i) => ctx.fillText(l, t.x, t.y + i * t.size * 1.2));
    }
    ctx.globalAlpha = 1;
    this.shown = now;
    this.told = told;
    return fading;
  }
  private spots: number[][] | null = null;
}
