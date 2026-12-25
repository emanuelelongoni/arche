// The living picture: one view, one clock, one canvas, and the words laid over it.
// Everything drawn is a function of the view (and of the wind); nothing here decides where things
// stand (layout.ts) or what a mark looks like (paint.ts).
import { clamp, lerp, onCubic, smooth, turn, type Cubic, type P } from "./geometry";
import { INTO_READINGS, SKIRT, type Box, type Dev, type Leaf, type Scene } from "./layout";
import { SHAPES, closed, css, hair, lookOf, mix, readPalette, taper, type Palette, type Rgb } from "./paint";
import { fly, type Flight, type View } from "./flight";

/** Something one can point at. A shelf is the way to the chapters of a tree, and has the tree's index. */
export type Spot = { type: "tree" | "root" | "shelf" | "canopy" | "dev" | "leaf"; index: number };

export interface Place {
  /** 3 for the garden, 2 for a tree, 1 for a canopy, 0 for a plant. */
  level: number;
  tree: number | null;
  inquiry: number | null;
  dev: number | null;
}

export interface Callbacks {
  onPlace(p: Place): void;
  onSettle(v: View): void;
  onFocus(s: Spot | null): void;
  /** The root pointed at or in focus, whose reason is to be told. */
  onRoot(index: number | null): void;
  open(href: string, newTab: boolean): void;
}

interface Label {
  el: HTMLElement;
  w: number;
  h: number;
  alpha: number;
  shown: boolean;
}

const HEADER = 56;
const same = (a: Spot | null, b: Spot | null) => a === b || (!!a && !!b && a.type === b.type && a.index === b.index);

export class PlantEngine {
  view: View = { x: 0, y: 0, k: 1 };
  kGarden = 0.17;
  kFar = 0.3;
  kMid = 1;
  kNear = 5;
  private kMax = 9;
  /** Time in ms of recent frames, for measuring. */
  frames: number[] = [];

  private ctx: CanvasRenderingContext2D;
  private W = 1;
  private H = 1;
  private dpr = 1;
  private palette: Palette;
  private shape: Record<keyof typeof SHAPES, Path2D>;
  private canopyPaths: Path2D[];
  private devPaths: Path2D[];
  private labels = new Map<string, Label>();
  private raf = 0;
  private last = 0;
  private flight: { path: Flight; t0: number; ms: number } | null = null;
  private wheel: { k: number; at: P } | null = null;
  private drift: P | null = null;
  private wind = 0;
  private settled = true;
  private hover: Spot | null = null;
  private focus: Spot | null = null;
  private dim = 0;
  private lit = new Set<number>();
  private litDevs = new Set<number>();
  private told: number | null = null;
  private place: Place = { level: 3, tree: null, inquiry: null, dev: null };
  private off: (() => void)[] = [];
  private tones: Rgb[];
  private tonesSide: Rgb[];
  private tonesYoung: Rgb[];
  private colours = new Map<string, string>();

  constructor(
    private canvas: HTMLCanvasElement,
    private words: HTMLElement,
    public scene: Scene,
    private still: boolean,
    private on: Callbacks,
  ) {
    this.ctx = canvas.getContext("2d")!;
    this.palette = readPalette(canvas);
    const p = this.palette;
    this.tones = [p.moss, p.sage, p.canopy, mix(p.canopy, p.deep, 0.5), mix(p.moss, p.sage, 0.5)];
    // Young foliage, for what is gathered and not written.
    this.tonesYoung = [mix(p.spring, p.mossSoft, 0.35), mix(p.moss, p.mossSoft, 0.55), mix(p.spring, p.mossSoft, 0.6), mix(p.moss, p.spring, 0.6), mix(p.spring, p.tint, 0.4)];
    this.tonesSide = [mix(p.moss, p.spring, 0.5), p.moss, mix(p.moss, p.sage, 0.4), mix(p.spring, p.moss, 0.3), p.moss];
    this.shape = Object.fromEntries(Object.entries(SHAPES).map(([k, d]) => [k, new Path2D(d)])) as Record<keyof typeof SHAPES, Path2D>;
    this.canopyPaths = scene.canopies.map((c) => closed(c.outline));
    this.devPaths = scene.devs.map((d) => closed(d.outline));
    this.resize();
    this.listen();
  }

  destroy() {
    cancelAnimationFrame(this.raf);
    clearTimeout(this.ahead);
    for (const f of this.off) f();
    for (const l of this.labels.values()) l.el.remove();
  }

  // ── The view ───────────────────────────────────────────────────────────────────────────────

  private fit(b: Box, pad: number): View {
    const w = this.W - 2 * pad;
    const h = this.H - HEADER - 1.4 * pad;
    return { x: (b.x0 + b.x1) / 2, y: (b.y0 + b.y1) / 2, k: Math.min(w / (b.x1 - b.x0), h / (b.y1 - b.y0)) };
  }

  resize() {
    const r = this.canvas.getBoundingClientRect();
    this.W = Math.max(1, r.width);
    this.H = Math.max(1, r.height);
    this.dpr = Math.min(2, window.devicePixelRatio || 1);
    this.canvas.width = Math.round(this.W * this.dpr);
    this.canvas.height = Math.round(this.H * this.dpr);
    const s = this.scene;
    this.kFar = Math.min(...s.trees.map((t) => this.fit(t.box, s.tall ? 8 : 24).k));
    this.kGarden = Math.min(this.home().k, this.kFar);
    this.kMid = Math.min(...s.canopies.map((c) => this.fit(c.box, s.tall ? 2 : 20).k));
    const near = s.devs.filter((d) => d.dev).map((d) => (s.tall ? d.scale : this.fit(d.region, 30).k)).sort((a, b) => a - b);
    // The nearest level is reached at the scale of a sheet; on a phone sheets differ, and the widest counts.
    this.kNear = Math.max((s.tall ? near[0] : near[near.length >> 1]) ?? 5, this.kMid * 2.6, 4.2);
    this.kMax = INTO_READINGS ? Math.max(this.kNear * 1.7, (near.at(-1) ?? 5) * 1.25) : this.kMid * (s.tall ? 2.6 : 2);
    this.measure();
    this.wake();
  }

  home(): View {
    return this.fit(this.scene.box, this.scene.tall ? 8 : 24);
  }
  viewOf(s: Spot): View {
    const { trees, roots, canopies, devs, leaves, tall } = this.scene;
    if (s.type === "tree") return this.fit(trees[s.index].box, tall ? 8 : 24);
    if (s.type === "shelf") return { x: trees[s.index].base.x, y: trees[s.index].base.y, k: this.kFar };
    if (s.type === "root") {
      // The soil from trunk to trunk, as near as lets the names of the strands stand.
      const [a, b] = roots[s.index].paths.map((c) => c[0]);
      const v = this.fit({ x0: Math.min(a.x, b.x) - 60, x1: Math.max(a.x, b.x) + 60, y0: a.y - 420, y1: this.scene.box.y1 - (tall ? 300 : 0) }, tall ? 4 : 30);
      return { ...v, k: clamp(v.k, this.kGarden, this.kMid * 0.7) };
    }
    if (s.type === "canopy") return this.fit(canopies[s.index].box, tall ? 2 : 20);
    if (s.type === "dev") {
      const d = devs[s.index];
      if (!INTO_READINGS) return { x: d.at.x, y: d.at.y, k: this.kMid * (tall ? 1.5 : 1.25) };
      if (!d.dev) return { x: d.at.x, y: d.at.y, k: Math.max(this.view.k, this.kMid * 1.2) };
      const v = this.fit({ ...d.region, y1: d.region.y1 + SKIRT }, 26);
      // On a phone the sheet is as wide as the screen; one taller than the screen is entered at its foot.
      if (tall) {
        const k = d.scale;
        const fits = (d.region.y1 - d.region.y0) * k < this.H - HEADER - 130;
        return { x: v.x, k, y: fits ? (d.region.y0 + d.region.y1) / 2 + 40 / k : d.region.y1 - (this.H - 130 - this.cy) / k };
      }
      // A little high, to leave room below for the title and the key.
      return { ...v, y: v.y + 6 / v.k };
    }
    const l = leaves[s.index];
    return { x: l.near.x, y: l.near.y, k: this.kNear * 1.25 };
  }

  /** Goes somewhere at once. */
  jump(v: View) {
    this.view = this.bounded(v);
    this.flight = this.wheel = this.drift = null;
    this.settled = false;
    this.wake();
  }

  flyTo(v: View) {
    const to = this.bounded(v);
    this.wheel = this.drift = null;
    if (this.still) {
      const stage = this.canvas.parentElement!;
      stage.style.transition = "opacity 140ms";
      stage.style.opacity = "0";
      setTimeout(() => {
        this.jump(to);
        stage.style.opacity = "1";
      }, 140);
      return;
    }
    const path = fly(this.view, to, Math.min(this.W, this.H * 1.4));
    this.flight = { path, t0: performance.now(), ms: clamp(path.length * 620, 420, 1700) };
    this.stir();
  }

  private bounded(v: View): View {
    const b = this.scene.box;
    return { k: clamp(v.k, this.kGarden * 0.72, this.kMax), x: clamp(v.x, b.x0, b.x1), y: clamp(v.y, b.y0, b.y1) };
  }

  /** How far each of the two openings has gone: canopies into fronds, fronds into plants. */
  get opening(): { t1: number; t0: number } {
    const f = Math.log(this.kFar);
    const m = Math.log(this.kMid);
    const n = Math.log(this.kNear);
    const k = Math.log(this.view.k);
    return { t1: clamp((k - f) / (m - f) / 0.8 - 0.14), t0: INTO_READINGS ? clamp((k - m) / (n - m) / 0.7 - 0.3) : 0 };
  }

  private get cx() {
    return this.W / 2;
  }
  private get cy() {
    return (this.H + HEADER) / 2;
  }
  private sx(x: number) {
    return (x - this.view.x) * this.view.k + this.cx;
  }
  private sy(y: number) {
    return (y - this.view.y) * this.view.k + this.cy;
  }
  private world(x: number, y: number): P {
    return { x: (x - this.cx) / this.view.k + this.view.x, y: (y - this.cy) / this.view.k + this.view.y };
  }
  private zoomAt(x: number, y: number, k: number) {
    const p = this.world(x, y);
    const kk = clamp(k, this.kGarden * 0.72, this.kMax);
    this.view = this.bounded({ k: kk, x: p.x - (x - this.cx) / kk, y: p.y - (y - this.cy) / kk });
  }

  /** One level out: from a plant to its canopy, from a canopy to the whole. */
  out() {
    const p = this.place;
    if (p.level === 0 && p.inquiry !== null) {
      this.flyTo(this.viewOf({ type: "canopy", index: p.inquiry }));
      this.setFocus(this.focus && p.dev !== null ? { type: "dev", index: p.dev } : null);
    } else if (p.level < 2 && p.tree !== null) {
      this.flyTo(this.viewOf({ type: "tree", index: p.tree }));
      this.setFocus(this.focus && p.inquiry !== null ? { type: "canopy", index: p.inquiry } : null);
    } else {
      this.flyTo(this.home());
      this.setFocus(this.focus && p.tree !== null ? { type: "tree", index: p.tree } : null);
    }
  }

  // ── Input ──────────────────────────────────────────────────────────────────────────────────

  private listen() {
    const c = this.canvas;
    const add = <K extends keyof HTMLElementEventMap>(el: HTMLElement, k: K, f: (e: HTMLElementEventMap[K]) => void, o?: AddEventListenerOptions) => {
      el.addEventListener(k, f, o);
      this.off.push(() => el.removeEventListener(k, f, o));
    };
    const pointers = new Map<number, P>();
    let moved = 0;
    let trail: { x: number; y: number; t: number }[] = [];
    let pinch = 0;
    const local = (e: MouseEvent): P => {
      const r = c.getBoundingClientRect();
      return { x: e.clientX - r.left, y: e.clientY - r.top };
    };

    add(c, "wheel", (e) => {
      e.preventDefault();
      const at = local(e);
      const unit = e.deltaMode === 1 ? 16 : e.deltaMode === 2 ? this.H : 1;
      const step = clamp(-e.deltaY * unit * (e.ctrlKey ? 0.011 : 0.0022), -0.5, 0.5);
      this.flight = this.drift = null;
      const k = clamp((this.wheel?.k ?? this.view.k) * Math.exp(step), this.kGarden * 0.72, this.kMax);
      this.wheel = { k, at };
      this.stir();
    }, { passive: false });

    add(c, "pointerdown", (e) => {
      if (e.button) return;
      c.setPointerCapture(e.pointerId);
      pointers.set(e.pointerId, local(e));
      if (pointers.size === 1) {
        moved = 0;
        trail = [];
      }
      pinch = 0;
      this.drift = this.flight = this.wheel = null;
    });
    add(c, "pointermove", (e) => {
      const now = local(e);
      const was = pointers.get(e.pointerId);
      if (!was) {
        if (e.pointerType !== "touch") this.point(now);
        return;
      }
      pointers.set(e.pointerId, now);
      if (pointers.size >= 2) {
        const [a, b] = [...pointers.values()];
        const d = Math.hypot(a.x - b.x, a.y - b.y);
        const m = { x: (a.x + b.x) / 2, y: (a.y + b.y) / 2 };
        if (pinch) this.zoomAt(m.x, m.y, (this.view.k * d) / pinch);
        this.view = this.bounded({ ...this.view, x: this.view.x - (now.x - was.x) / 2 / this.view.k, y: this.view.y - (now.y - was.y) / 2 / this.view.k });
        pinch = d;
        moved = 99;
        this.stir();
        return;
      }
      moved += Math.hypot(now.x - was.x, now.y - was.y);
      if (moved < 5) return;
      c.style.cursor = "grabbing";
      this.view = this.bounded({ ...this.view, x: this.view.x - (now.x - was.x) / this.view.k, y: this.view.y - (now.y - was.y) / this.view.k });
      trail.push({ ...now, t: e.timeStamp });
      if (trail.length > 6) trail.shift();
      this.stir();
    });
    const up = (e: PointerEvent, cancelled: boolean) => {
      if (!pointers.delete(e.pointerId)) return;
      pinch = 0;
      if (pointers.size) return;
      c.style.cursor = "";
      if (moved < 5) {
        if (!cancelled) this.click(local(e), e.metaKey || e.ctrlKey);
        return;
      }
      const a = trail[0];
      const b = trail.at(-1);
      if (!this.still && a && b && b.t - a.t > 8 && e.timeStamp - b.t < 60) {
        this.drift = { x: (b.x - a.x) / (b.t - a.t), y: (b.y - a.y) / (b.t - a.t) };
        this.stir();
      }
    };
    add(c, "pointerup", (e) => up(e, false));
    add(c, "pointercancel", (e) => up(e, true));
    add(c, "pointerleave", () => this.setHover(null));
    // Safari sends pinches on a trackpad as gestures; without this the whole page would zoom.
    const stop = (e: Event) => e.preventDefault();
    for (const g of ["gesturestart", "gesturechange"]) {
      c.addEventListener(g, stop);
      this.off.push(() => c.removeEventListener(g, stop));
    }
    const ro = new ResizeObserver(() => this.resize());
    ro.observe(c);
    this.off.push(() => ro.disconnect());
  }

  private point(p: P) {
    const s = this.hit(p);
    this.setHover(s);
    const dead = (s?.type === "dev" && !this.scene.devs[s.index].dev) || (s?.type === "root" && this.focus?.type === "root" && this.focus.index === s.index);
    this.canvas.style.cursor = s && !dead ? "pointer" : "";
  }

  /** What stands under a point of the screen, at this distance. */
  private hit(p: P): Spot | null {
    const { t1, t0 } = this.opening;
    const inLabel = (key: string) => {
      const l = this.labels.get(key);
      if (!l || !l.shown) return false;
      const x = Number(l.el.dataset.x);
      const y = Number(l.el.dataset.y);
      return p.x >= x - 4 && p.x <= x + l.w + 4 && p.y >= y - 3 && p.y <= y + l.h + 3;
    };
    if (t0 > 0.55) {
      let best: Spot | null = null;
      let near = 1;
      this.scene.leaves.forEach((l, i) => {
        const L = l.near.s * this.view.k;
        const x = this.sx(l.near.x) + Math.sin(l.near.a) * L * 0.5;
        const y = this.sy(l.near.y) - Math.cos(l.near.a) * L * 0.5;
        const d = Math.hypot(p.x - x, p.y - y) / (L * 0.62 + 4);
        if (d < near || (near === 1 && inLabel(`leaf${i}`))) {
          near = Math.min(d, 0.99);
          best = { type: "leaf", index: i };
        }
      });
      if (best) return best;
    }
    if (t1 > 0.45) {
      for (let i = 0; i < this.scene.devs.length; i++) {
        if (inLabel(`dev${i}`) || inLabel(`open${i}`)) return { type: "dev", index: i };
      }
      if (t0 < 0.6) {
        const w = this.world(p.x, p.y);
        let best: Spot | null = null;
        let near = 26;
        this.scene.devs.forEach((d, i) => {
          for (const t of [0.1, 0.35, 0.6, 0.85, 1]) {
            const q = onCubic(d.frond, t);
            const e = Math.hypot(q.x - w.x, q.y - w.y);
            if (e < near) {
              near = e;
              best = { type: "dev", index: i };
            }
          }
        });
        if (best) return best;
      }
    }
    if (t1 < 0.5) {
      const w = this.world(p.x, p.y);
      const shelf = this.scene.trees.findIndex((_, i) => inLabel(`shelf${i}`));
      if (shelf >= 0) return { type: "shelf", index: shelf };
      let root = this.scene.roots.findIndex((_, i) => inLabel(`root${i}`));
      if (root < 0 && w.y > this.scene.ground) {
        let near = (this.scene.tall ? 18 : 13) / this.view.k;
        this.scene.roots.forEach((o, i) => {
          for (const c of o.paths) {
            for (let n = 3; n <= 80; n++) {
              const q = onCubic(c, n / 80);
              const d = Math.hypot(q.x - w.x, q.y - w.y);
              if (d < near) {
                near = d;
                root = i;
              }
            }
          }
        });
      }
      if (root >= 0) return { type: "root", index: root };
      if (this.place.level === 3) {
        // From this far one goes to a tree, and not past it.
        const i = this.scene.trees.findIndex((t, i) => inLabel(`tree${i}`) || (w.x > t.box.x0 && w.x < t.box.x1 && w.y > t.box.y0 && w.y < this.scene.ground));
        return i >= 0 ? { type: "tree", index: i } : null;
      }
      const i = this.scene.canopies.findIndex((_, i) => this.inside(this.canopyPaths[i], w));
      if (i >= 0) return { type: "canopy", index: i };
    }
    return null;
  }

  private inside(path: Path2D, p: P) {
    // The path would be taken through the transform that drawing left behind, and the point would not.
    this.ctx.setTransform(1, 0, 0, 1, 0, 0);
    return this.ctx.isPointInPath(path, p.x, p.y);
  }

  private click(p: P, newTab: boolean) {
    const s = this.hit(p);
    if (s) this.enter(s, newTab);
    else if (this.focus?.type === "root") this.setFocus(null);
  }

  /** Goes into a thing, or opens it when it is already open before the reader. */
  enter(s: Spot, newTab = false) {
    if (s.type === "leaf") this.on.open(`/atom/${this.scene.leaves[s.index].id}`, newTab);
    else if (s.type === "canopy" || s.type === "tree") this.flyTo(this.viewOf(s));
    else if (s.type === "shelf") this.on.open(this.scene.trees[s.index].chapters!.href, newTab);
    else if (s.type === "root") {
      this.setFocus(s);
      if (this.view.k < this.viewOf(s).k * 0.9) this.flyTo(this.viewOf(s));
    }
    else {
      const d = this.scene.devs[s.index];
      if (!d.dev) return;
      if (!INTO_READINGS || newTab || (this.opening.t0 > 0.6 && this.place.dev === s.index)) this.on.open(`/read/${d.dev}`, newTab);
      else this.flyTo(this.viewOf(s));
    }
  }

  enterFocus() {
    const s = this.focus;
    if (!s) return this.step(0, -1);
    this.enter(s);
    // Going in moves the focus to the first thing inside.
    if (s.type === "tree") this.setFocus({ type: "canopy", index: this.scene.trees[s.index].canopies[0] });
    if (s.type === "canopy") this.setFocus({ type: "dev", index: this.scene.canopies[s.index].devs[0] });
  }

  open(href: string, newTab: boolean) {
    this.on.open(href, newTab);
  }

  private setHover(s: Spot | null) {
    if (same(s, this.hover)) return;
    this.hover = s;
    this.relight();
  }

  setFocus(s: Spot | null) {
    if (!same(s, this.focus)) {
      this.focus = s;
      this.relight();
      this.on.onFocus(s);
    }
  }

  /** The leaves and stems that belong to what is pointed at. */
  private relight() {
    this.lit.clear();
    this.litDevs.clear();
    const s = this.hover ?? this.focus;
    if (s?.type === "leaf") {
      this.lit.add(s.index);
      for (const j of this.scene.leaves[s.index].needs) this.lit.add(j);
      const [a, b] = this.scene.devs[this.scene.leaves[s.index].dev].leaves;
      for (let i = a; i < b; i++) if (this.scene.leaves[i].needs.includes(s.index)) this.lit.add(i);
    } else if (s?.type === "dev") {
      this.litDevs.add(s.index);
      for (const e of this.scene.stems) {
        if (e.to === s.index) this.litDevs.add(e.from);
        if (e.from === s.index) this.litDevs.add(e.to);
      }
    }
    const told = s?.type === "root" ? s.index : null;
    if (told !== this.told) this.on.onRoot((this.told = told));
    this.wake();
  }

  /** Whether a canopy, or what it belongs to or is joined by, is what one points at. */
  private isLit(canopy: number, s: Spot | null): boolean {
    if (!s) return false;
    if (s.type === "canopy") return s.index === canopy;
    if (s.type === "tree") return this.scene.canopies[canopy].tree === s.index;
    if (s.type === "root") return this.scene.roots[s.index].from === canopy || this.scene.roots[s.index].to === canopy;
    return false;
  }

  /** Arrow keys: the nearest thing of this level in a direction. */
  step(dx: number, dy: number) {
    const { level, tree, inquiry, dev } = this.place;
    const { trees, roots, canopies, devs, leaves, ground } = this.scene;
    const all = <T,>(type: Spot["type"], list: T[], at: (x: T) => P) => list.map((x, index) => ({ spot: { type, index } as Spot, at: at(x) }));
    const below = [
      ...all("root", roots, (o) => o.mid),
      ...all("shelf", trees, (t) => ({ x: t.base.x, y: ground + 60 })).filter((o) => trees[o.spot.index].chapters),
    ];
    const places =
      level === 3
        ? [...all("tree", trees, (t) => ({ x: t.base.x, y: (t.box.y0 + ground) / 2 })), ...below]
        : level === 2
          ? [...all("canopy", canopies, (c) => c.centre), ...below]
          : level === 1
            ? all("dev", devs, (d) => d.at)
            : all("leaf", leaves, (l) => l.near).filter((o) => dev === null || leaves[o.spot.index].dev === dev);
    const now = places.find((o) => same(o.spot, this.focus));
    let next: (typeof places)[number] | undefined;
    if (!now) {
      const first = level === 3 ? 0 : level === 2 ? trees[tree ?? 0].canopies[0] : level === 1 ? canopies[inquiry ?? 0].devs[0] : dev === null ? -1 : devs[dev].leaves[0];
      next = places.find((o) => o.spot.index === first);
    } else {
      let best = Infinity;
      for (const o of places) {
        if (o === now) continue;
        const along = (o.at.x - now.at.x) * dx + (o.at.y - now.at.y) * dy;
        const off = Math.abs((o.at.x - now.at.x) * dy) + Math.abs((o.at.y - now.at.y) * dx);
        if (along <= 0 || off > along * 2.4) continue;
        const cost = along + off * 1.6;
        if (cost < best) {
          best = cost;
          next = o;
        }
      }
    }
    if (!next) return;
    this.setFocus(next.spot);
    const { at } = next;
    const x = this.sx(at.x);
    const y = this.sy(at.y);
    const m = Math.min(130, this.W * 0.22);
    if (x < m || x > this.W - m || y < HEADER + m || y > this.H - m) this.flyTo(next.spot.type === "root" ? this.viewOf(next.spot) : { ...this.view, x: lerp(this.view.x, at.x, 0.8), y: lerp(this.view.y, at.y, 0.8) });
  }

  // ── For writing on the tree (lib/study/space.ts) ───────────────────────────────────────────

  onFrame: (() => void) | null = null;
  scale() {
    return this.view.k;
  }
  anchors() {
    return this.scene.canopies.map((c) => ({ key: c.name, quote: c.title, x: this.sx(c.centre.x), y: this.sy(c.centre.y) }));
  }

  // ── The clock ──────────────────────────────────────────────────────────────────────────────

  /** Movement: it raises a little wind. */
  private stir() {
    this.settled = false;
    if (!this.still) this.wind = 1;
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
    const dt = this.last ? Math.min(50, now - this.last) : 16;
    if (this.last) {
      this.frames.push(now - this.last);
      if (this.frames.length > 600) this.frames.shift();
    }
    this.last = now;
    let moving = false;
    if (this.flight) {
      const t = clamp((now - this.flight.t0) / this.flight.ms);
      const e = t < 0.5 ? 4 * t ** 3 : 1 - (-2 * t + 2) ** 3 / 2;
      this.view = this.flight.path.at(e);
      if (t >= 1) this.flight = null;
      else moving = true;
    }
    if (this.wheel) {
      const k = this.still ? this.wheel.k : this.view.k * (this.wheel.k / this.view.k) ** (1 - Math.exp(-dt / 70));
      this.zoomAt(this.wheel.at.x, this.wheel.at.y, k);
      if (Math.abs(Math.log(this.wheel.k / this.view.k)) < 0.0015) this.wheel = null;
      else moving = true;
    }
    if (this.drift) {
      const d = this.drift;
      this.view = this.bounded({ ...this.view, x: this.view.x - (d.x * dt) / this.view.k, y: this.view.y - (d.y * dt) / this.view.k });
      const f = Math.exp(-dt / 210);
      this.drift = Math.hypot(d.x, d.y) < 0.02 ? null : { x: d.x * f, y: d.y * f };
      moving ||= !!this.drift;
    }
    const calm = !moving;
    if (calm && !this.settled) {
      this.settled = true;
      this.on.onSettle(this.view);
    }
    if (this.wind > 0) {
      if (calm) this.wind *= Math.exp(-dt / 1500);
      if (this.wind < 0.015) this.wind = 0;
      else moving = true;
    }
    const want = this.lit.size || this.litDevs.size ? 1 : 0;
    if (this.dim !== want) {
      this.dim += (want - this.dim) * (1 - Math.exp(-dt / 90));
      if (Math.abs(want - this.dim) < 0.01) this.dim = want;
      moving = true;
    }
    this.locate();
    this.draw(now);
    if (this.write(dt, calm)) moving = true;
    this.onFrame?.();
    if (moving && !this.raf) this.raf = requestAnimationFrame(this.tick);
  };

  /** Which inquiry and development the reader stands before. */
  private locate() {
    const { t1, t0 } = this.opening;
    const level = t0 > 0.5 ? 0 : t1 > 0.5 ? 1 : this.view.k > Math.sqrt(this.kGarden * this.kFar) || this.scene.trees.length < 2 ? 2 : 3;
    let inquiry: number | null = null;
    let dev: number | null = null;
    if (level < 2) {
      inquiry = nearest(this.scene.canopies.map((c) => c.box), this.view);
      if (level === 0) {
        dev = nearest(this.scene.devs.map((d) => d.region), this.view);
        if (dev !== null) inquiry = this.scene.devs[dev].inquiry;
        if (dev !== null && !this.scene.devs[dev].dev) dev = null;
      }
    }
    const tree = level === 3 ? null : inquiry === null ? nearest(this.scene.trees.map((t) => t.box), this.view) : this.scene.canopies[inquiry].tree;
    const p = this.place;
    if (p.level !== level || p.tree !== tree || p.inquiry !== inquiry || p.dev !== dev) {
      this.place = { level, tree, inquiry, dev };
      this.on.onPlace(this.place);
    }
  }

  // ── Drawing ────────────────────────────────────────────────────────────────────────────────

  private curve(c: Cubic): Cubic {
    return c.map((p) => ({ x: this.sx(p.x), y: this.sy(p.y) })) as Cubic;
  }

  private draw(now: number) {
    const { ctx, scene, palette: pal, W, H, dpr } = this;
    const { k } = this.view;
    const { t1, t0 } = this.opening;
    const far = 1 - smooth(t1);
    const s1 = smooth(t1);
    const s0 = smooth(t0);
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    ctx.clearRect(0, 0, W, H);

    this.drawGround();
    this.drawRoots(1 - smooth(t1 * 1.6));

    const inWorld = (scale = 1, about: P = { x: 0, y: 0 }) =>
      ctx.setTransform(dpr * k * scale, 0, 0, dpr * k * scale, dpr * (this.sx(about.x) - about.x * k * scale), dpr * (this.sy(about.y) - about.y * k * scale));

    // Trunks between canopies.
    const breadth = Math.sqrt(k);
    for (const t of scene.trunks) {
      const lit = this.hover?.type === "canopy" && (t.from === this.hover.index || t.to === this.hover.index);
      ctx.fillStyle = css(mix(pal.moss, pal.mossSoft, lit ? 0 : 0.3), lerp(t.slight ? 0.4 : 0.6, 0.15, s1) * (1 - s0));
      taper(ctx, this.curve(t.path), t.w0 * breadth, t.w1 * breadth);
    }

    // Canopies: three uneven washes and a hairline.
    scene.canopies.forEach((c, i) => {
      if (!this.visible(c.box, 40)) return;
      const lit = this.isLit(i, this.hover);
      const focus = this.isLit(i, this.focus);
      const wash = lerp(lerp(0.62, 0.3, s1), 0.12, s0) + (lit ? 0.14 : 0);
      const g = ctx.createLinearGradient(0, c.box.y0, 0, c.box.y1);
      g.addColorStop(0, css(mix(pal.white, pal.tint, 0.55), wash));
      g.addColorStop(1, css(pal.mossSoft, wash));
      for (const [scale, dx, dy] of [[1.045, 14, 10], [1, 0, 0], [0.93, -12, 16]] as const) {
        inWorld(scale, { x: c.centre.x + dx * 6, y: c.centre.y + dy * 6 });
        ctx.fillStyle = g;
        ctx.globalAlpha = 0.5;
        ctx.fill(this.canopyPaths[i]);
      }
      ctx.globalAlpha = 1;
      inWorld();
      ctx.lineWidth = (focus ? 1.6 : 0.8) / k;
      ctx.strokeStyle = css(focus || lit ? pal.canopy : pal.moss, focus ? 0.9 : lerp(0.5, 0.3, s0));
      ctx.stroke(this.canopyPaths[i]);
    });
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);

    // Stems between developments.
    const stemAlpha = lerp(0.2, 1, s1);
    // Once a sheet is open the stems of the level above are gone.
    const gone = 1 - smooth((t0 - 0.15) / 0.6);
    for (const e of scene.stems) {
      const lit = this.litDevs.size > 0 && this.litDevs.has(e.from) && this.litDevs.has(e.to);
      const quiet = this.litDevs.size && !lit ? 1 - 0.55 * this.dim : 1;
      const spine = e.role === "spine";
      const colour = lit ? pal.canopy : spine ? mix(pal.sage, pal.canopy, 0.35) : mix(pal.moss, pal.mossSoft, 0.35);
      const a = stemAlpha * quiet * (spine ? 0.86 : 0.8) * gone;
      const path = this.curve(e.path);
      if (e.optional) {
        ctx.strokeStyle = css(mix(pal.sage, pal.mossSoft, 0.3), a);
        ctx.lineWidth = 1.1;
        ctx.setLineDash([1.5, 5]);
        ctx.lineCap = "round";
        ctx.beginPath();
        ctx.moveTo(path[0].x, path[0].y);
        ctx.bezierCurveTo(path[1].x, path[1].y, path[2].x, path[2].y, path[3].x, path[3].y);
        ctx.stroke();
        ctx.setLineDash([]);
      } else {
        ctx.fillStyle = css(colour, a);
        const w = k < 1 ? k ** 0.6 : k ** 0.42;
        taper(ctx, path, e.w0 * w, e.w1 * w);
      }
    }

    const wind = this.wind * smooth(this.wind);
    const sway = (x: number, own: number) => (wind ? wind * 0.05 * Math.sin(now / 620 + x * 0.004 + own * 5) : 0);

    // Developments: midribs, buds, and the ground each covers when open.
    scene.devs.forEach((d, i) => {
      if (!this.visible(d.foot, 60)) return;
      const quiet = this.litDevs.size && !this.litDevs.has(i) ? 1 - 0.55 * this.dim : 1;
      const lit = this.litDevs.has(i);
      const focus = this.focus?.type === "dev" && this.focus.index === i;
      if (!d.dev) this.drawBud(d, s1, s0, quiet, lit, sway(d.at.x, 0.3));
      else {
        if (s0 > 0.02) {
          const grow = lerp(0.35, 1, s0);
          inWorld(grow, d.at);
          ctx.fillStyle = css(mix(pal.white, pal.air, 0.4), 0.8 * s0);
          ctx.fill(this.devPaths[i]);
          ctx.lineWidth = 0.8 / (k * grow);
          ctx.strokeStyle = css(pal.moss, 0.42 * s0);
          if (d.gathered) ctx.setLineDash([5 / (k * grow), 4 / (k * grow)]);
          ctx.stroke(this.devPaths[i]);
          ctx.setLineDash([]);
          ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
        }
        const rib = this.rib(d, smooth(t0 * 1.35));
        ctx.fillStyle = css(d.role === "spine" ? pal.sage : mix(pal.moss, pal.sage, 0.3), lerp(0, lerp(0.95, 0.62, s0), s1) * quiet);
        if (d.gathered) hair(ctx, this.curve(rib), pal.sage, lerp(0, 0.95, s1) * quiet, lerp(1, 1.5, s0) * Math.min(1, k ** 0.5), true);
        else taper(ctx, this.curve(rib), lerp(2.6, 5.2, s0) * Math.min(1, k ** 0.5), lerp(0.8, 1.6, s0));
        if (s0 > 0) this.drawBoughs(d, rib, s0, quiet);
      }
      if (focus) {
        const q = d.dev ? this.rib(d, smooth(t0 * 1.35)) : d.frond;
        const m = onCubic(q, 0.55);
        ctx.strokeStyle = css(pal.canopy, 0.9 * (1 - s0));
        ctx.lineWidth = 1.2;
        ctx.beginPath();
        ctx.ellipse(this.sx(m.x), this.sy(m.y), 52 * k, 44 * k, d.side * 0.5, 0, 7);
        ctx.stroke();
      }
    });

    this.drawLeaves(t1, t0, far, sway);
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
  }

  private rib(d: Dev, t: number): Cubic {
    if (t <= 0) return d.frond;
    return d.frond.map((p, i) => ({ x: lerp(p.x, d.stem[i].x, t), y: lerp(p.y, d.stem[i].y, t) })) as Cubic;
  }

  /** The boughs and sprigs of an opening plant: they grow out from the stem as it rights itself. */
  private drawBoughs(d: Dev, rib: Cubic, s0: number, quiet: number) {
    const { ctx, palette: pal } = this;
    const out = smooth((s0 - 0.2) / 0.35);
    const up = smooth((s0 - 0.52) / 0.33);
    const last = smooth((s0 - 0.74) / 0.26);
    const dx = rib[0].x - d.stem[0].x;
    const dy = rib[0].y - d.stem[0].y;
    const moved = (c: Cubic) => this.curve(c.map((p) => ({ x: p.x + dx, y: p.y + dy })) as Cubic);
    if (d.gathered) {
      // Not grown yet: the same shape in hairlines.
      d.boughs.forEach((c, i) => hair(ctx, moved(c), pal.sage, 0.95 * quiet, 1.4, true, i % 2 ? up : out));
      if (last > 0.05) for (const c of d.sprigs) hair(ctx, moved(c), mix(pal.sage, pal.moss, 0.35), 0.8 * quiet, 1, false, last);
      return;
    }
    ctx.fillStyle = css(d.role === "spine" ? pal.sage : mix(pal.moss, pal.sage, 0.3), 0.62 * quiet);
    d.boughs.forEach((c, i) => {
      const t = i % 2 ? up : out;
      if (t > 0) taper(ctx, moved(c), i % 2 ? 3.2 : 4.4, i % 2 ? 1.6 : 3.2, 0, t);
    });
    ctx.fillStyle = css(mix(pal.sage, pal.moss, 0.35), 0.75 * quiet);
    if (last > 0.05) for (const c of d.sprigs) taper(ctx, moved(c), 2.4, 1.2, 0, last);
  }

  private drawGround() {
    const { ctx, palette: pal, W, H, scene } = this;
    const { k } = this.view;
    const y = this.sy(scene.ground);
    if (y > H + 60) return;
    const line = (x: number, amp: number, len: number, off: number) => y + off * k + amp * k * Math.sin((x - this.cx) / k / len + this.view.x / len + off);
    for (const [amp, len, off, alpha] of [[26, 900, -26, 0.4], [18, 620, 0, 0.75]] as const) {
      ctx.beginPath();
      ctx.moveTo(0, H);
      for (let x = 0; x <= W + 24; x += 24) ctx.lineTo(x, line(x, amp, len, off));
      ctx.lineTo(W, H);
      ctx.closePath();
      const g = ctx.createLinearGradient(0, y - 40 * k, 0, Math.max(y + 160 * k, y + 60));
      g.addColorStop(0, css(mix(pal.air4, pal.vellum, 0.3), alpha));
      g.addColorStop(1, css(pal.air3, 0));
      ctx.fillStyle = g;
      ctx.fill();
    }
    // Each trunk comes out of the ground, and has short roots that only hold it there.
    const w = Math.sqrt(k);
    const { t1, t0 } = this.opening;
    for (const { fork, base } of scene.trees) {
      ctx.fillStyle = css(mix(pal.sage, pal.moss, 0.4), lerp(0.62, 0.8, t1) * (1 - 0.4 * t0));
      taper(ctx, this.curve([{ x: base.x, y: base.y + 14 }, { x: fork.x - 6, y: base.y - 50 }, { x: fork.x + 16, y: fork.y + 60 }, fork]), 26 * w, 8.5 * w);
      ctx.fillStyle = css(mix(pal.sage, pal.moss, 0.5), 0.34);
      for (const [dx, dy, b] of [[-150, 26, 9], [-74, 44, 8], [-16, 50, 7], [70, 42, 8], [134, 22, 9]] as const) {
        const { x, y } = base;
        taper(ctx, this.curve([{ x, y: y + 4 }, { x: x + dx * 0.16, y: y + 20 }, { x: x + dx * 0.55, y: y + dy * 0.5 }, { x: x + dx, y: y + dy }]), b * w, 0.8);
      }
    }
  }

  /** What one tree takes from another, or is compared with, below the ground. */
  private drawRoots(alpha: number) {
    if (alpha <= 0) return;
    const { ctx, palette: pal, scene } = this;
    const w = Math.sqrt(this.view.k);
    const chosen = [this.hover, this.focus].find((s) => s?.type === "root")?.index;
    scene.roots.forEach((o, i) => {
      const lit = i === chosen || [this.hover, this.focus].some((s) => s?.type === "canopy" && this.isLit(s.index, { type: "root", index: i }));
      const a = alpha * (lit ? 0.95 : chosen === undefined ? 0.72 : 0.36);
      const [down, up] = o.paths.map((c) => this.curve(c));
      const colour = lit ? pal.canopy : mix(pal.sage, pal.moss, 0.3);
      if (o.kind === "comparison") {
        for (const c of [down, up]) hair(ctx, c, colour, a, lit ? 2 : 1.6, "dots");
        return;
      }
      // It is thickest where it is taken up.
      ctx.fillStyle = css(colour, a);
      const wide = lit ? 1.25 : 1;
      taper(ctx, down, Math.max(3 * w, 1) * wide, Math.max(5 * w, 1.6) * wide);
      taper(ctx, [...up].reverse() as Cubic, Math.max(5 * w, 1.6) * wide, Math.max(11 * w, 3) * wide);
    });
  }

  private drawBud(d: Dev, s1: number, s0: number, quiet: number, lit: boolean, sway: number) {
    const { ctx, palette: pal, dpr } = this;
    const { k } = this.view;
    const stalk: Cubic = this.curve(d.frond);
    const alpha = lerp(0.35, 1, s1) * quiet * (1 - smooth(s0 * 1.4));
    ctx.fillStyle = css(mix(pal.moss, pal.mossSoft, 0.25), alpha);
    const w = Math.min(1, k ** 0.6);
    taper(ctx, stalk, 2.2 * w, 1 * w);
    const tip = stalk[3];
    const a = Math.atan2(stalk[3].x - stalk[2].x, stalk[2].y - stalk[3].y) + sway;
    const L = 23 * (k < 1 ? k : k ** 0.4);
    const cos = Math.cos(a) * dpr;
    const sin = Math.sin(a) * dpr;
    ctx.setTransform(cos * L, sin * L, -sin * L, cos * L, tip.x * dpr, tip.y * dpr);
    ctx.fillStyle = css(pal.air, 0.9 * alpha);
    ctx.fill(this.shape.bud);
    ctx.strokeStyle = css(lit ? pal.canopy : pal.sage, alpha);
    ctx.lineWidth = 1.05 / L;
    ctx.stroke(this.shape.bud);
    ctx.stroke(this.shape.sepals);
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
  }

  private pose(l: Leaf, t1: number, t0: number, out: { x: number; y: number; a: number; s: number; open: number }) {
    const { far, mid, near } = l;
    const u = smooth(clamp(t1 * 1.45 - l.delay * 0.45));
    const v = smooth(clamp(t0 * 1.55 - l.delay * 0.55));
    // Paths bow a little, so that leaves arrive as if carried and not as if pulled.
    const bow = Math.sin(Math.PI * u) * (l.own - 0.5) * 0.36;
    const x = lerp(far.x, mid.x, u) + (far.y - mid.y) * bow;
    const y = lerp(far.y, mid.y, u) - (far.x - mid.x) * bow;
    out.x = lerp(x, near.x, v);
    out.y = lerp(y, near.y, v);
    out.a = turn(turn(far.a, mid.a, u), near.a, v);
    out.s = Math.exp(lerp(lerp(Math.log(far.s), Math.log(mid.s), u), Math.log(near.s), v));
    out.open = v;
  }

  private drawLeaves(t1: number, t0: number, far: number, sway: (x: number, own: number) => number) {
    const { ctx, scene, palette: pal, dpr } = this;
    const { k } = this.view;
    const q = { x: 0, y: 0, a: 0, s: 0, open: 0 };
    const p = { x: 0, y: 0, a: 0, s: 0, open: 0 };
    const s1 = smooth(t1);

    scene.devs.forEach((d, di) => {
      if (!d.dev) return;
      if (t1 > 0.98 && !this.visible(d.foot, 80)) return;
      const grown = smooth((smooth(t0) - 0.8) / 0.2);
      const devQuiet = this.litDevs.size && !this.litDevs.has(di) ? 1 - 0.55 * this.dim : 1;
      const tones = d.gathered ? this.tonesYoung : d.role === "spine" ? this.tones : this.tonesSide;
      const wood = d.gathered ? "y" : d.role === "spine" ? "s" : "t";

      // Twigs first, under the leaves.
      if (t0 > 0) {
        ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
        ctx.lineCap = "round";
        for (let i = d.leaves[0]; i < d.leaves[1]; i++) {
          const l = scene.leaves[i];
          this.pose(l, t1, t0, q);
          if (q.open <= 0) continue;
          const bx = this.sx(q.x);
          const by = this.sy(q.y);
          const chosen = this.lit.has(i);
          const way = (ax: number, ay: number): Cubic => {
            const h = ay - by;
            return [{ x: ax, y: ay }, { x: ax + (bx - ax) * 0.42, y: ay - h * 0.36 }, { x: bx - (bx - ax) * 0.06, y: by + Math.abs(h) * 0.46 }, { x: bx, y: by }];
          };
          const quiet = this.lit.size ? 1 - (chosen ? 0.2 : 0.5) * this.dim : 1;
          const tip = (j: number): [number, number] => {
            this.pose(scene.leaves[j], t1, t0, p);
            const L = p.s * k * 0.55;
            return [this.sx(p.x) + Math.sin(p.a) * L, this.sy(p.y) - Math.cos(p.a) * L];
          };
          // The twig that holds it reaches from its sprig, once that has grown, to the leaf as it arrives.
          const held = smooth((q.open - 0.84) / 0.16) * grown;
          if (held > 0) {
            const t = l.twig.map((c, n) => ({ x: this.sx(c.x + ((q.x - l.near.x) * n) / 3), y: this.sy(c.y + ((q.y - l.near.y) * n) / 3) })) as Cubic;
            ctx.fillStyle = css(mix(pal.sage, pal.moss, 0.35), 0.75 * held * quiet);
            taper(ctx, t, 1.8, 1.1);
          }
          // What it needs, for the leaf pointed at only.
          if (chosen) l.needs.forEach((j) => {
            const on = this.lit.size > 0 && this.lit.has(j) && (this.isPointed(i) || this.isPointed(j));
            if (!on) return;
            const c = way(...tip(j));
            ctx.strokeStyle = css(pal.canopy, 0.7 * this.dim * q.open);
            ctx.lineWidth = 1.5;
            ctx.beginPath();
            ctx.moveTo(c[0].x, c[0].y);
            ctx.bezierCurveTo(c[1].x, c[1].y, c[2].x, c[2].y, c[3].x, c[3].y);
            ctx.stroke();
          });
        }
      }

      for (let i = d.leaves[0]; i < d.leaves[1]; i++) {
        const l = scene.leaves[i];
        this.pose(l, t1, t0, q);
        const x = this.sx(q.x);
        const y = this.sy(q.y);
        const L0 = q.s * k;
        if (x < -L0 - 20 || x > this.W + L0 + 20 || y < -L0 - 20 || y > this.H + L0 + 20) continue;
        const look = lookOf(l.kind);
        const kind = smooth((q.open - 0.25) / 0.55);
        const chosen = this.lit.has(i);
        const quiet = devQuiet * (this.lit.size && !chosen ? 1 - 0.55 * this.dim : 1);
        const breadth = lerp(lerp(0.56, 0.33, s1), look.wide, kind);
        const L = L0 * lerp(1, look.long, kind) * (this.isPointed(i) ? 1.12 : 1);
        const a = q.a + sway(q.x, l.own);
        const cos = Math.cos(a) * dpr * L;
        const sin = Math.sin(a) * dpr * L;
        // Unit y runs down the leaf, so (0, -1) goes to the tip.
        ctx.setTransform(cos * breadth * 1.1, sin * breadth * 1.1, -sin, cos, x * dpr, y * dpr);
        const tone = (l.own * tones.length) | 0;
        const alpha = lerp(lerp(0.34 + 0.4 * l.own, 0.92, s1), 1, q.open) * quiet;
        ctx.globalAlpha = alpha;
        if (kind < 1 && (look.shape !== "leaf" || kind === 0)) {
          ctx.globalAlpha = alpha * (1 - kind);
          ctx.fillStyle = css(tones[tone]);
          ctx.fill(this.shape.leaf);
          ctx.globalAlpha = alpha * kind;
        }
        if (kind > 0) {
          const step = Math.round(kind * 12);
          if (look.fill) {
            const target = pal[look.fill];
            ctx.fillStyle = this.colour(`${wood}${tone}${look.fill}${step}`, () => (look.shape === "leaf" ? mix(tones[tone], target, step / 12) : target));
            ctx.fill(this.shape[look.shape]);
          }
          if (look.line) {
            ctx.globalAlpha = alpha * kind;
            ctx.strokeStyle = css(pal[look.line]);
            ctx.lineWidth = 1.25 / L;
            ctx.stroke(this.shape[look.shape]);
            if (look.shape === "berry") ctx.stroke(this.shape.calyx);
          }
          ctx.globalAlpha = alpha * kind * 0.8;
          ctx.lineWidth = 1 / L;
          if (look.veins) {
            ctx.strokeStyle = css(pal[look.veins]);
            ctx.stroke(this.shape.veins);
          } else if (look.shape !== "berry") {
            ctx.strokeStyle = css(look.line ? pal[look.line] : pal.air, 0.7);
            ctx.stroke(this.shape.midrib);
          }
        }
        if (this.focus?.type === "leaf" && this.focus.index === i) {
          ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
          ctx.globalAlpha = 0.9;
          ctx.strokeStyle = css(pal.canopy);
          ctx.lineWidth = 1.2;
          ctx.beginPath();
          ctx.arc(x + Math.sin(a) * L * 0.5, y - Math.cos(a) * L * 0.5, L * 0.66, 0, 7);
          ctx.stroke();
        }
      }
    });
    ctx.globalAlpha = 1;
  }

  private colour(key: string, make: () => Rgb): string {
    let c = this.colours.get(key);
    if (!c) this.colours.set(key, (c = css(make())));
    return c;
  }

  private isPointed(leaf: number) {
    const s = this.hover ?? this.focus;
    return s?.type === "leaf" && s.index === leaf;
  }

  private visible(b: Box, pad: number) {
    return this.sx(b.x1) > -pad && this.sx(b.x0) < this.W + pad && this.sy(b.y1) > -pad && this.sy(b.y0) < this.H + pad;
  }

  // ── Words ──────────────────────────────────────────────────────────────────────────────────

  private label(key: string, className: string, html: () => string, widest?: number): Label {
    let l = this.labels.get(key);
    if (!l) {
      const el = document.createElement("div");
      el.className = `word ${className}`;
      el.innerHTML = html();
      if (widest) el.style.maxWidth = `${Math.floor(widest)}px`;
      this.words.append(el);
      l = { el, w: el.offsetWidth, h: el.offsetHeight, alpha: 0, shown: false };
      this.labels.set(key, l);
    }
    return l;
  }

  private ahead = 0;
  private slots = new Map<number, Map<number, Slot>>();

  /**
   * Where the words of each development of a canopy stand beside it: under its frond, unless a stem
   * or another's words are there as one sees the whole canopy. Then the nearest place, or the width
   * of lines, that is free, or has least in it. Found once, so that words do not move about.
   */
  private slotsOf(canopy: number): Map<number, Slot> {
    const known = this.slots.get(canopy);
    if (known) return known;
    const { scene } = this;
    const mine = scene.canopies[canopy].devs;
    const { k, x: cx, y: cy } = this.viewOf({ type: "canopy", index: canopy });
    const walk = (c: Cubic) => Array.from({ length: 31 }, (_, i) => onCubic(c, i / 30)).map((p) => ({ x: p.x * k, y: p.y * k }));
    const lines = [...scene.stems.filter((s) => mine.includes(s.to)).map((s) => walk(s.path)), ...mine.map((i) => walk(scene.devs[i].frond))];
    const leaves = mine.flatMap((i) => scene.leaves.slice(...scene.devs[i].leaves).map((l) => ({ x: l.mid.x * k, y: l.mid.y * k })));

    // How the words fall for each width and side. All are set and then all are read, so that the page is laid out once for each.
    const labels = new Map(mine.map((i) => [i, this.devLabel(i)]));
    const set = (i: number, side: 1 | -1, width: number) => {
      const { el } = labels.get(i)!;
      el.style.maxWidth = width && scene.devs[i].dev ? `${width}px` : "";
      el.classList.toggle("word--left", side < 0);
    };
    const falls = new Map<number, { side: 1 | -1; width: number; w: number; h: number; lines: Box[]; order: number }[]>(mine.map((i) => [i, []]));
    (scene.tall ? [158, 138, 176] : [206, 178, 236, 156]).forEach((width, order) => {
      for (const side of [1, -1] as const) {
        for (const i of mine) set(i, side, width);
        for (const i of mine) {
          if (order > 0 && !scene.devs[i].dev) continue;
          const { el } = labels.get(i)!;
          const own = el.getBoundingClientRect();
          const range = document.createRange();
          range.selectNodeContents(el);
          const text = [...range.getClientRects()].map((b) => ({ x0: b.left - own.left, x1: b.right - own.left, y0: b.top - own.top, y1: b.bottom - own.top }));
          falls.get(i)!.push({ side, width, w: own.width, h: own.height, lines: text, order });
        }
      }
    });

    const out = new Map<number, Slot>();
    const taken = new Map<number, Box>();
    const choose = (i: number) => {
      const d = scene.devs[i];
      const bud = !d.dev;
      const from = bud ? onCubic(d.frond, 1) : d.at;
      let best: { slot: Slot; cost: number; whole: Box } | null = null;
      for (const { side, width, w, h, lines: text, order } of falls.get(i)!) {
        const downs = bud ? [-h * 0.62, -h * 1.05, -h * 0.1, 8, -h - 12] : [7, 16, 27, 40, -h * 0.5, -h - 6, 54, (d.foot.y0 - from.y) * k - h - 4];
        const outs = bud ? [27, 14] : [16, 30, 46, 10, 64, 84];
        for (const [di, down] of downs.entries()) {
          for (const reach of outs) {
            let cost = order * 0.6 + di * 0.7 + Math.abs(reach - outs[0]) * 0.05 + (side === d.side ? 0 : 3);
            if (best && cost >= best.cost) continue;
            const x = from.x * k + (side > 0 ? reach : -reach - w);
            const y = from.y * k + down;
            const whole = { x0: x, x1: x + w, y0: y, y1: y + h };
            const within = (p: P, m: number) =>
              p.x > whole.x0 - m && p.x < whole.x1 + m && p.y > whole.y0 - m && p.y < whole.y1 + m &&
              text.some((b) => p.x > x + b.x0 - m && p.x < x + b.x1 + m && p.y > y + b.y0 + 3 - m && p.y < y + b.y1 - 3 + m);
            for (const [j, o] of taken) if (j !== i && o.x0 < whole.x1 + 5 && o.x1 > whole.x0 - 5 && o.y0 < whole.y1 + 4 && o.y1 > whole.y0 - 4) cost += 30;
            if (whole.x0 < cx * k - this.W / 2 + 6 || whole.x1 > cx * k + this.W / 2 - 6) cost += 9;
            if (whole.y1 > cy * k + (this.H - HEADER) / 2 - 4) cost += 9;
            for (const line of lines) if (line.some((p) => within(p, 3))) cost += 14;
            for (const leaf of leaves) if (within(leaf, 7)) cost += 4;
            if (!best || cost < best.cost) best = { slot: { side, out: reach, down, width }, cost, whole };
          }
        }
      }
      out.set(i, best!.slot);
      taken.set(i, best!.whole);
    };
    const order = [...mine].sort((a, b) => rankOf(scene.devs[a]) - rankOf(scene.devs[b]) || a - b);
    // The second time each knows where all the others are.
    for (let round = 0; round < 3; round++) order.forEach(choose);
    for (const [i, slot] of out) {
      set(i, slot.side, slot.width);
      const f = falls.get(i)!.find((f) => f.side === slot.side && (f.width === slot.width || !scene.devs[i].dev))!;
      Object.assign(labels.get(i)!, { w: Math.round(f.w), h: Math.round(f.h) });
    }
    this.slots.set(canopy, out);
    return out;
  }

  private devLabel(i: number): Label {
    const d = this.scene.devs[i];
    return this.label(`dev${i}`, `word--dev word--${d.role} ${d.side < 0 ? "word--left" : ""} ${d.dev ? "" : "word--bud"}`, () => (d.dev ? d.question + (d.gathered ? GATHERED : "") : d.handle.replaceAll("-", " ")));
  }

  /** How far below the ground the roots go, in units. */
  private get deepest() {
    return Math.max(0, ...this.scene.roots.map((o) => o.mid.y - this.scene.ground));
  }

  /** Moves a word of a certain width in from the edge of the screen. */
  private whole(x: number, w: number) {
    return this.W < 720 ? clamp(x, 8, Math.max(8, this.W - w - 8)) : x;
  }

  /** Sizes change with the fonts and with the screen. */
  measure() {
    this.slots.clear();
    // Found ahead of time, a canopy at a time, so that nothing waits when one first comes near.
    clearTimeout(this.ahead);
    const next = () => {
      const c = this.scene.canopies.findIndex((_, i) => !this.slots.has(i));
      if (c < 0) return;
      this.slotsOf(c);
      this.ahead = window.setTimeout(next, 40);
    };
    this.ahead = window.setTimeout(next, 250);
    this.words.style.setProperty("--names", "1");
    for (const l of this.labels.values()) {
      l.w = l.el.offsetWidth;
      l.h = l.el.offsetHeight;
    }
    this.hang();
    this.wake();
  }

  private treeName(i: number) {
    return this.label(`tree${i}`, "word--tree", () => `<b>${this.scene.trees[i].title}</b>`);
  }

  private shelfName(i: number) {
    return this.label(`shelf${i}`, "word--shelf", () => `${this.scene.trees[i].chapters!.label}<i aria-hidden="true"></i>`);
  }

  /** At the ends of a middling screen a name stands a little away from the roots, which fall steeply there. */
  private aside(i: number) {
    return this.scene.tall ? 0 : (i === 0 ? -1 : i === this.scene.trees.length - 1 ? 1 : 0) * clamp((1300 - this.W) * 0.12, 0, 40);
  }

  /**
   * How the names of the trees hang under them in the garden: as large as neighbours allow, down to a
   * size that is still a title, and from there on in as many rows as it takes.
   */
  private hang() {
    const { trees, tall } = this.scene;
    const at = trees.map((t, i) => t.base.x * this.kGarden + this.aside(i));
    const names = trees.map((_, i) => this.treeName(i));
    let size = 1;
    for (let i = 1; i < at.length; i++) size = Math.min(size, (at[i] - at[i - 1] - 8) / ((names[i].w + names[i - 1].w) / 2));
    this.words.style.setProperty("--names", String(clamp(size, tall ? 0.72 : 0.6, 1)));
    for (const l of names) {
      l.w = l.el.offsetWidth;
      l.h = l.el.offsetHeight;
    }
    const left = this.W / 2 - this.home().x * this.kGarden;
    const rows = (labels: (Label | null)[]) => {
      const ends: number[] = [];
      return labels.map((l, i) => {
        if (!l) return 0;
        const x = this.whole(at[i] - l.w / 2 + left, l.w);
        let row = ends.findIndex((end) => end + 6 <= x);
        if (row < 0) row = ends.length;
        ends[row] = x + l.w;
        return row;
      });
    };
    this.nameRow = rows(names);
    this.shelfRow = tall ? [] : rows(trees.map((t, i) => (t.chapters ? this.shelfName(i) : null)));
  }

  private nameRow: number[] = [];
  private shelfRow: number[] = [];

  /**
   * Places the words. Each asks for a place in order of importance and is shown only if nothing
   * before it is there; one already shown gives way a little later than it would be admitted,
   * so that words do not flicker at the edge. Returns whether any is still fading.
   */
  private write(dt: number, calm: boolean): boolean {
    const { scene } = this;
    const { t1, t0 } = this.opening;
    const taken: { x0: number; y0: number; x1: number; y1: number }[] = [];
    const seen = new Set<string>();
    let fading = false;
    const ease = this.still ? 1 : 1 - Math.exp(-dt / 85);

    const put = (key: string, l: Label, x: number, y: number, strength: number, solid = false, slack = 0) => {
      seen.add(key);
      const inView = x > -l.w && x < this.W && y > HEADER - l.h && y < this.H;
      const m = l.shown ? 0 : 3;
      const box = { x0: x - m, y0: y - m + slack, x1: x + l.w + m, y1: y + l.h + m - slack };
      const free = solid || !taken.some((b) => b.x0 < box.x1 && b.x1 > box.x0 && b.y0 < box.y1 && b.y1 > box.y0);
      l.shown = inView && strength > 0.02 && free;
      if (l.shown) taken.push({ x0: x, y0: y + slack, x1: x + l.w, y1: y + l.h - slack });
      const want = l.shown ? strength : 0;
      l.alpha += (want - l.alpha) * ease;
      if (Math.abs(want - l.alpha) < 0.012) l.alpha = want;
      else fading = true;
      const s = l.el.style;
      if (l.alpha <= 0) {
        if (s.visibility !== "hidden") s.visibility = "hidden";
        return;
      }
      s.visibility = "visible";
      s.opacity = String(l.alpha);
      // Whole pixels at rest keep the letters sharp.
      const px = calm ? Math.round(x) : x;
      const py = calm ? Math.round(y) : y;
      s.transform = `translate3d(${px}px,${py}px,0)`;
      l.el.dataset.x = String(px);
      l.el.dataset.y = String(py);
    };

    const pointed = this.hover ?? this.focus;

    const a2 = 1 - smooth((t1 - 0.1) / 0.34);
    if (a2 > 0) {
      // From the garden the names of the trees and, where there is room, short names of the inquiries; from a tree
      // the questions too. One gives way to the other half way between the two distances.
      const near = scene.trees.length < 2 ? 1 : smooth((Math.log(this.view.k / this.kGarden) / Math.log(this.kFar / this.kGarden) - (scene.tall ? 0.63 : 0.35)) / (scene.tall ? 0.25 : 0.4));
      scene.canopies.forEach((c, i) => {
        const middle = (l: Label) => [this.sx(c.centre.x) - l.w / 2, this.sy(c.centre.y) - l.h / 2] as const;
        if (near > 0) {
          const l = this.label(`canopy${i}`, "word--inquiry", () => `<b>${c.title}</b><span>${c.question}</span>`);
          put(`canopy${i}`, l, ...middle(l), a2 * near, true);
        }
        if (near < 1 && !scene.tall) {
          const l = this.label(`name${i}`, "word--inquiry word--brief", () => `<b>${c.title}</b>`);
          // A line is taller than its letters, so that names one above the other may come near. In a garden of many
          // trees the crowns are small and close: then fewer names stand, each clear of the next and whole.
          const [x, y] = middle(l);
          const many = scene.trees.length > 8;
          put(`name${i}`, l, x, y, many && (x < 4 || x + l.w > this.W - 4) ? 0 : a2 * (1 - near), false, many ? 2 : 8);
        }
      });
      scene.trees.forEach((t, i) => {
        const x = this.sx(t.base.x);
        const y = this.sy(scene.ground);
        const aside = this.aside(i);
        if (near < 1) {
          const l = this.treeName(i);
          // Under its trunk, and whole on the screen; on a phone, where the trunks are near, below the roots as well.
          put(`tree${i}`, l, this.whole(x - l.w / 2 + aside, l.w), y + (scene.tall ? this.deepest * this.view.k + 14 : 40) + this.nameRow[i] * l.h, a2 * (1 - near), true);
        }
        if (t.chapters && !scene.tall) {
          const l = this.shelfName(i);
          l.el.classList.toggle("is-lit", pointed?.type === "shelf" && pointed.index === i);
          // Under the name; and when that is gone, beside the foot of the trunk.
          put(`shelf${i}`, l, x + (near < 0.5 ? aside - l.w / 2 : 62), y + (near < 0.5 ? 118 + Math.max(0, ...this.nameRow) * 30 + this.shelfRow[i] * 24 : 9), a2 * clamp(Math.abs(near - 0.5) * 5 - 1.2), true);
        }
      });
      // The two ends of a strand, once there is room between it and the one above.
      // On a phone they bend too much to carry one.
      const room = scene.tall ? 0 : smooth((this.view.k * 124 - 26) / 8);
      scene.roots.forEach((o, i) => {
        const chosen = pointed?.type === "root" && pointed.index === i;
        if (room <= 0) return;
        const l = this.label(`root${i}`, `word--root word--${o.kind}`, () => `${scene.canopies[o.from].title}<i aria-hidden="true"></i>${scene.canopies[o.to].title}`);
        l.el.classList.toggle("is-lit", chosen);
        put(`root${i}`, l, this.sx(o.mid.x) - l.w / 2, this.sy(o.mid.y) - l.h - 3, a2 * (chosen ? 1 : room));
      });
    }

    const a1 = smooth((t1 - 0.5) / 0.36);
    if (a1 > 0) {
      const order = [...scene.devs.keys()].sort((a, b) => rankOf(scene.devs[a]) - rankOf(scene.devs[b]) || a - b);
      if (pointed?.type === "dev") order.unshift(...order.splice(order.indexOf(pointed.index), 1));
      for (const i of order) {
        const d = scene.devs[i];
        if (!this.visible(d.foot, 260)) continue;
        const bud = !d.dev;
        const l = this.devLabel(i);
        l.el.classList.toggle("is-lit", this.litDevs.has(i));
        const tip = onCubic(d.frond, 1);
        const quiet = this.litDevs.size && !this.litDevs.has(i) ? 1 - 0.5 * this.dim : 1;
        const from = bud ? tip : d.at;
        const slot = this.slotsOf(d.inquiry).get(i)!;
        const away = slot.side * slot.out * (bud ? Math.max(1, this.view.k ** 0.4) : 1);
        const x = this.sx(from.x) + (slot.side > 0 ? away : away - l.w);
        const y = this.sy(from.y) + slot.down;
        // When its plant opens, the title goes from the frond to the foot of the plant.
        const leave = smooth((t0 - 0.2) / 0.3);
        put(`dev${i}`, l, x, y, a1 * quiet * (bud ? 1 - smooth(t0 * 1.6) : 1 - leave));
        const arrive = smooth((t0 - 0.5) / 0.3);
        if (!bud && arrive > 0) {
          const f = this.label(`open${i}`, "word--dev word--open", () => d.question + (d.gathered ? GATHERED : ""));
          put(`open${i}`, f, this.sx((d.region.x0 + d.region.x1) / 2) - f.w / 2, this.sy(d.region.y1) + 11, arrive * quiet);
        }
      }
    }

    const a0 = smooth((t0 - 0.8) / 0.18);
    if (a0 > 0) {
      const inView = scene.devs.flatMap((d) => (d.dev && this.visible(d.foot, 40) ? [d] : []));
      const ids = inView.flatMap((d) => Array.from({ length: d.leaves[1] - d.leaves[0] }, (_, i) => d.leaves[0] + i));
      const weight = (i: number) => (pointed?.type === "leaf" && pointed.index === i ? -9 : this.lit.has(i) ? -5 : 0) + kindRank(scene.leaves[i].kind);
      ids.sort((a, b) => weight(a) - weight(b) || a - b);
      for (const i of ids) {
        const n = scene.leaves[i];
        const X = this.sx(n.near.x);
        const Y = this.sy(n.near.y);
        if (X < -190 || X > this.W + 190 || Y < 0 || Y > this.H + 40) continue;
        const l = this.label(`leaf${i}`, `word--atom ${n.side < 0 ? "word--left" : ""}`, () => n.title, scene.devs[n.dev].room);
        l.el.classList.toggle("is-lit", this.isPointed(i));
        const quiet = this.lit.size && !this.lit.has(i) ? 1 - 0.55 * this.dim : 1;
        const L = n.near.s * this.view.k;
        // Beside the leaf, on its outer side.
        const off = Math.min(L * 0.62, 40) + 9;
        put(`leaf${i}`, l, n.side > 0 ? X + off : X - off - l.w, Y - L * 0.45 - l.h / 2, a0 * quiet);
      }
    }

    for (const [key, l] of this.labels) {
      if (seen.has(key) || (l.alpha === 0 && !l.shown)) continue;
      l.shown = false;
      l.alpha = l.alpha < 0.02 ? 0 : l.alpha * (1 - ease);
      if (l.alpha === 0) l.el.style.visibility = "hidden";
      else {
        l.el.style.opacity = String(l.alpha);
        fading = true;
      }
    }
    return fading;
  }
}

/** Where words stand: on which side, how far out and how far down, in pixels, and how wide they may run. */
type Slot = { side: 1 | -1; out: number; down: number; width: number };
const GATHERED = ` <small>to come</small>`;
const rankOf = (d: Dev) => (d.dev ? 0 : 3) + (d.role === "spine" ? 0 : 1);
const kindRank = (kind: string) => ({ statement: 0, definition: 0, technique: 1, comparison: 1, "refuted-claim": 2, example: 2, proof: 3, witness: 4, problem: 5 })[kind] ?? 2;

function nearest(boxes: Box[], p: P): number | null {
  let best: number | null = null;
  let d = Infinity;
  boxes.forEach((b, i) => {
    const dx = Math.max(b.x0 - p.x, 0, p.x - b.x1);
    const dy = Math.max(b.y0 - p.y, 0, p.y - b.y1);
    const e = Math.hypot(dx, dy) * 1000 + Math.hypot((b.x0 + b.x1) / 2 - p.x, (b.y0 + b.y1) / 2 - p.y);
    if (e < d) {
      d = e;
      best = i;
    }
  });
  return best;
}
