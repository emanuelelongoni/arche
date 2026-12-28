// A picture that can be turned: places in space, seen by a camera, on a flat canvas. What stands there is a scene's
// business (scenes/); here are the camera, the hand, and the words.

export type Point = [x: number, y: number, z: number];
/** Where a place is on the canvas, how much nearness enlarges it, and how near it is. */
export type Seen = [x: number, y: number, scale: number, near: number];
export interface Camera {
  yaw: number;
  pitch: number;
  zoom: number;
  x: number;
  y: number;
  z: number;
}
export interface Scene {
  /** Which item stands at each place. */
  items: number[];
  places: Point[];
  camera: Camera;
  /** Names that belong to no single item. `front`: only while they are not behind the picture. */
  names: { text: string; at: Point; front?: boolean }[];
  /** How many items are named while nothing is chosen, and which first. */
  few: number;
  weight(place: number): number;
  /** Draws everything but the words, and puts where each place is into `pen.at`. `lit`: the places to show; null is all. */
  paint(pen: Pen, lit: Set<number> | null): void;
  /** What is shown together with a place, if not what the order says. */
  with?(place: number): Set<number>;
  /** Where the camera goes for a place. */
  toward(place: number, now: Camera): Partial<Camera>;
}
export interface Pen {
  cx: CanvasRenderingContext2D;
  small: boolean;
  /** Pixels for a length of 1 in the middle. */
  unit: number;
  to(p: Point): Seen;
  at: Seen[];
  chosen: number;
  strong: Set<number>;
  /** Where a scene wrote words itself. */
  taken: Box[];
}
/** Left, top, right, bottom. */
type Box = [number, number, number, number];
interface Hooks {
  title(item: number): string;
  onPick(item: number | null): void;
  /** What of the canvas the panel covers. */
  covered(): { left: number; top: number; bottom: number };
}

export const TAU = Math.PI * 2;
export const clamp = (v: number, a: number, b: number) => Math.min(b, Math.max(a, v));
export type Rgb = [number, number, number];
export const mix = (a: Rgb, b: Rgb, t: number) => `rgb(${a.map((v, i) => Math.round(v + (b[i] - v) * t)).join(" ")})`;
/** The turn that brings a side to the front, by the shorter way. */
export const turnTo = (side: number, from: number) => from + (((((side - from) % TAU) + TAU + Math.PI) % TAU) - Math.PI);
/** Shares of a circle for groups, by a power of their size, with a gap between them. */
export function sectors(sizes: number[], power: number, gap: number): [from: number, to: number][] {
  const share = sizes.map((s) => s ** power);
  const all = share.reduce((a, b) => a + b, 0) || 1;
  let at = 0;
  return share.map((s) => {
    const from = at;
    at += (s / all) * TAU;
    return s ? [from + gap, at - gap] : [from, from];
  });
}
export function path(cx: CanvasRenderingContext2D, points: Seen[], close = false) {
  cx.beginPath();
  points.forEach((p, i) => (i ? cx.lineTo(p[0], p[1]) : cx.moveTo(p[0], p[1])));
  if (close) cx.closePath();
}

const FARTHEST = 0.4;
const NEAREST = 9;
const EYE = 3.4;

export class Space {
  private cx: CanvasRenderingContext2D;
  private scene: Scene | null = null;
  private place = new Map<number, number>();
  private camera: Camera = { yaw: 0, pitch: 0.6, zoom: 1, x: 0, y: 0, z: 0 };
  private flight: { since: number; long: number; from: Camera; to: Camera; rise: boolean } | null = null;
  private rise = 1;
  private lit: Set<number> | null = null;
  private strong = new Set<number>();
  private chosen = -1;
  private hover = -1;
  private wide = 0;
  private high = 0;
  private frame = 0;
  private at: Seen[] = [];
  private middle = [0, 0];
  private unit = 1;
  private hands = new Map<number, { x: number; y: number }>();
  private gone = new AbortController();

  // Fields of its own instead of `private` in the brackets, which Node cannot read in the tests.
  private canvas: HTMLCanvasElement;
  private hooks: Hooks;
  private still: boolean;
  constructor(canvas: HTMLCanvasElement, hooks: Hooks, still: boolean) {
    this.canvas = canvas;
    this.hooks = hooks;
    this.still = still;
    this.cx = canvas.getContext("2d")!;
    const signal = this.gone.signal;
    const size = new ResizeObserver(() => this.size());
    size.observe(canvas);
    signal.addEventListener("abort", () => size.disconnect());
    this.listen(signal);
    this.size();
  }

  destroy() {
    this.gone.abort();
    cancelAnimationFrame(this.frame);
  }

  show(scene: Scene) {
    this.scene = scene;
    this.place = new Map(scene.items.map((item, i) => [item, i]));
    this.hover = this.chosen = -1;
    this.lit = null;
    this.camera = { ...scene.camera };
    if (!this.still) {
      this.camera.yaw -= 0.35;
      this.rise = 0;
      this.fly({ yaw: scene.camera.yaw }, 1100, true);
    }
    this.stir();
  }

  has = (item: number) => this.place.has(item);

  /** What is chosen, what is shown with it (null: everything), and what among that stands out. */
  choose(item: number | null, lit: Iterable<number> | null, strong: Iterable<number>, move: boolean) {
    if (!this.scene) return;
    const places = (items: Iterable<number>) => new Set([...items].flatMap((i) => this.place.get(i) ?? []));
    const before = this.chosen;
    this.chosen = item === null ? -1 : (this.place.get(item) ?? -1);
    this.strong = places(strong);
    this.lit = this.chosen >= 0 && this.scene.with ? this.scene.with(this.chosen) : lit && places(lit);
    if (move && this.chosen >= 0) this.fly(this.scene.toward(this.chosen, this.camera));
    else if (this.scene.with && before >= 0 && this.chosen < 0) this.fly({ ...this.scene.camera, yaw: this.camera.yaw });
    this.stir();
  }
  /** Brings an item to the front without choosing it. */
  face(item: number) {
    const i = this.place.get(item);
    if (this.scene && i !== undefined) this.fly(this.scene.toward(i, this.camera));
  }

  private fly(to: Partial<Camera>, long = 700, rise = false) {
    const goal = { ...this.camera, ...to };
    if (this.still) {
      this.camera = goal;
      return this.stir();
    }
    this.flight = { since: performance.now(), long, from: { ...this.camera }, to: goal, rise };
    this.stir();
  }
  private land() {
    this.flight = null;
    this.rise = 1;
  }

  private size() {
    const sharp = Math.min(2, window.devicePixelRatio || 1);
    this.wide = this.canvas.clientWidth;
    this.high = this.canvas.clientHeight;
    this.canvas.width = this.wide * sharp;
    this.canvas.height = this.high * sharp;
    this.cx.setTransform(sharp, 0, 0, sharp, 0, 0);
    // A canvas that has a new size is empty until it is drawn.
    cancelAnimationFrame(this.frame);
    this.draw();
  }

  /** Draws once more, soon. Nothing is drawn while nothing changes. */
  stir() {
    this.frame ||= requestAnimationFrame(() => this.draw());
  }

  private draw() {
    this.frame = 0;
    const { cx, scene } = this;
    cx.clearRect(0, 0, this.wide, this.high);
    if (!scene) return;
    if (this.flight) {
      const { since, long, from, to, rise } = this.flight;
      const t = clamp((performance.now() - since) / long, 0, 1);
      const e = 1 - (1 - t) ** 3;
      for (const k of Object.keys(to) as (keyof Camera)[]) this.camera[k] = from[k] + (to[k] - from[k]) * e;
      if (rise) this.rise = e;
      if (t < 1) this.stir();
      else this.land();
    }
    const { yaw, pitch, zoom, x: ox, y: oy, z: oz } = this.camera;
    const cover = this.hooks.covered();
    const small = this.wide <= 760;
    const wide = this.wide - cover.left;
    const high = this.high - cover.bottom - cover.top;
    const unit = (this.unit = Math.min(wide / 2.55, high / 1.75) * zoom);
    const [mx, my] = (this.middle = [cover.left + wide / 2, cover.top + high / 2]);
    const [sy, cy, sp, cp] = [Math.sin(yaw), Math.cos(yaw), Math.sin(pitch), Math.cos(pitch)];
    const pen: Pen = {
      cx,
      small,
      unit,
      at: new Array(scene.places.length),
      chosen: this.chosen,
      strong: this.strong,
      taken: [],
      to: ([px, py, pz]) => {
        const x = px - ox;
        const y = py * this.rise - oy;
        const z = pz - oz;
        const deep = x * sy + z * cy;
        const near = deep * cp + y * sp;
        const s = EYE / Math.max(0.3, EYE - near);
        return [mx + (x * cy - z * sy) * unit * s, my - (y * cp - deep * sp) * unit * s, s, near];
      },
    };
    cx.save();
    scene.paint(pen, this.lit);
    cx.restore();
    this.at = pen.at;
    this.words(pen, scene, cover);
  }

  private words(pen: Pen, scene: Scene, cover: { left: number; top: number; bottom: number }) {
    const { cx, small } = pen;
    const { lit, hover, chosen } = this;
    const style = getComputedStyle(this.canvas);
    const taken: Box[] = [
      ...pen.taken,
      [0, 0, this.wide, cover.top],
      cover.left ? [0, 0, cover.left, this.high] : [0, this.high - cover.bottom, this.wide, this.high],
    ];
    cx.textAlign = "left";
    cx.lineJoin = "round";
    cx.lineWidth = 4;
    cx.strokeStyle = style.backgroundColor;
    cx.fillStyle = style.color;
    const say = (text: string, p: Seen, size: number, must: boolean, name = false): boolean => {
      cx.font = `${name ? "italic " : ""}${size}px ${style.fontFamily}`;
      const lines = name ? [text] : wrap(cx, text, 190);
      const w = Math.max(...lines.map((l) => cx.measureText(l).width));
      const h = lines.length * size * 1.15;
      const spots = name ? [[-w / 2, 0]] : [[10, -h / 2], [-w - 10, -h / 2], [-w / 2, -h - 9], [-w / 2, 10]];
      const boxes = spots.map(([a, b]) => [p[0] + a, p[1] + b, p[0] + a + w, p[1] + b + h] as Box);
      const inside = (r: number[]) => r[0] >= 4 && r[2] <= this.wide - 4 && r[3] <= this.high - 4;
      const free = boxes.find((r) => inside(r) && !taken.some((q) => r[0] < q[2] + 3 && r[2] > q[0] - 3 && r[1] < q[3] + 2 && r[3] > q[1] - 2)) ?? (must ? boxes.find(inside) : undefined);
      if (!free) return false;
      taken.push(free);
      lines.forEach((l, i) => {
        const y = free[1] + size * (0.88 + 1.15 * i);
        cx.strokeText(l, free[0], y);
        cx.fillText(l, free[0], y);
      });
      return true;
    };
    const size = small ? 13 : 15.5;
    const title = (i: number) => this.hooks.title(scene.items[i]);
    const first = new Set([hover, chosen, ...this.strong].filter((i) => i >= 0 && pen.at[i]));
    for (const i of first) say(title(i), pen.at[i], size + 1, i === hover || i === chosen);
    cx.globalAlpha = lit ? 0.7 : 1;
    for (const n of scene.names) {
      const p = pen.to(n.at);
      if (!n.front || p[3] > -0.62) say(n.text, p, small ? 14 : 20, false, true);
    }
    cx.globalAlpha = 1;
    let left = small ? 7 : lit ? 24 : scene.few;
    const others = [...(lit ?? pen.at.keys())].filter((i) => pen.at[i] && !first.has(i)).sort((a, b) => scene.weight(b) - scene.weight(a) || a - b);
    for (const i of others.slice(0, 260)) {
      if (!left) break;
      if (say(title(i), pen.at[i], size, false)) left--;
    }
  }

  private pick(x: number, y: number, far: number): number {
    let best = -1;
    let least = far;
    this.at.forEach((p, i) => {
      if (!p) return;
      const d = Math.hypot(p[0] - x, p[1] - y) + (this.lit && !this.lit.has(i) ? 6 : 0);
      if (d < least) (least = d), (best = i);
    });
    return best;
  }

  private turn(yaw: number, pitch: number) {
    this.camera.yaw += yaw;
    this.camera.pitch = clamp(this.camera.pitch + pitch, 0.06, 1.45);
    this.stir();
  }
  private shift(dx: number, dy: number) {
    const s = 1 / this.unit;
    this.camera.x -= dx * Math.cos(this.camera.yaw) * s;
    this.camera.z += dx * Math.sin(this.camera.yaw) * s;
    this.camera.y += dy * s;
  }
  /** Zooms to a point of the canvas, which stays where it is. */
  zoom(by: number, x = this.middle[0], y = this.middle[1]) {
    this.land();
    const next = clamp(this.camera.zoom * by, FARTHEST, NEAREST);
    const real = next / this.camera.zoom;
    this.shift((x - this.middle[0]) * (1 / real - 1), (y - this.middle[1]) * (1 / real - 1));
    this.camera.zoom = next;
    this.stir();
  }

  private listen(signal: AbortSignal) {
    const { canvas, hands } = this;
    let moved = 0;
    const local = (e: PointerEvent | WheelEvent) => {
      const box = canvas.getBoundingClientRect();
      return { x: e.clientX - box.left, y: e.clientY - box.top };
    };
    canvas.addEventListener(
      "pointerdown",
      (e) => {
        canvas.setPointerCapture(e.pointerId);
        if (!hands.size) moved = 0;
        hands.set(e.pointerId, local(e));
        this.land();
      },
      { signal },
    );
    canvas.addEventListener(
      "pointermove",
      (e) => {
        const now = local(e);
        const was = hands.get(e.pointerId);
        if (!was) {
          const over = e.pointerType === "mouse" ? this.pick(now.x, now.y, 14) : -1;
          if (over !== this.hover) {
            this.hover = over;
            canvas.style.cursor = over >= 0 ? "pointer" : "";
            this.stir();
          }
          return;
        }
        const [dx, dy] = [now.x - was.x, now.y - was.y];
        moved += Math.abs(dx) + Math.abs(dy);
        if (hands.size === 2) {
          const other = [...hands].find(([id]) => id !== e.pointerId)![1];
          const gap = (a: { x: number; y: number }) => Math.hypot(a.x - other.x, a.y - other.y) || 1;
          this.shift(dx / 2, dy / 2);
          this.zoom(gap(now) / gap(was), (now.x + other.x) / 2, (now.y + other.y) / 2);
        } else if (e.shiftKey) {
          this.shift(dx, dy);
          this.stir();
        } else this.turn(-dx * 0.006, dy * 0.005);
        hands.set(e.pointerId, now);
      },
      { signal },
    );
    const up = (e: PointerEvent) => {
      if (!hands.delete(e.pointerId) || hands.size || e.type !== "pointerup" || moved > 6) return;
      const { x, y } = local(e);
      const i = this.pick(x, y, e.pointerType === "mouse" ? 14 : 24);
      this.hooks.onPick(i < 0 ? null : this.scene!.items[i]);
    };
    canvas.addEventListener("pointerup", up, { signal });
    canvas.addEventListener("pointercancel", up, { signal });
    canvas.addEventListener("pointerleave", () => this.hover >= 0 && ((this.hover = -1), this.stir()), { signal });
    canvas.addEventListener(
      "wheel",
      (e) => {
        e.preventDefault();
        const { x, y } = local(e);
        this.zoom(Math.exp(-e.deltaY * 0.0016), x, y);
      },
      { signal, passive: false },
    );
    canvas.addEventListener(
      "keydown",
      (e) => {
        if (e.metaKey || e.ctrlKey || e.altKey) return;
        const turn = { ArrowLeft: [0.15, 0], ArrowRight: [-0.15, 0], ArrowUp: [0, 0.08], ArrowDown: [0, -0.08] }[e.key];
        if (turn) this.land(), this.turn(turn[0], turn[1]);
        else if (e.key === "+" || e.key === "=") this.zoom(1.25);
        else if (e.key === "-") this.zoom(1 / 1.25);
        else return;
        e.preventDefault();
      },
      { signal },
    );
  }
}

/** At most three lines, broken between words. */
function wrap(cx: CanvasRenderingContext2D, text: string, most: number): string[] {
  const lines = [""];
  for (const word of text.split(" ")) {
    const last = lines[lines.length - 1];
    const longer = last ? `${last} ${word}` : word;
    if (last && cx.measureText(longer).width > most) lines.push(word);
    else lines[lines.length - 1] = longer;
  }
  if (lines.length > 3) lines.splice(3, Infinity), (lines[2] += "…");
  return lines;
}
