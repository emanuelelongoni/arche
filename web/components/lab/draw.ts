import { SIDES, STEP, attitude, letGo, step, turn, type State } from "../../lib/lab/book";

export interface Eye {
  yaw: number;
  pitch: number;
}
type Dot = readonly [number, number];
export const RED = "#ff4a36";
/** How far the eye is, in centimetres. */
const FAR = 90;

const seen = (v: number[], { yaw, pitch }: Eye) => {
  const x = v[0] * Math.cos(yaw) + v[2] * Math.sin(yaw);
  const z = v[2] * Math.cos(yaw) - v[0] * Math.sin(yaw);
  return [x, v[1] * Math.cos(pitch) - z * Math.sin(pitch), v[1] * Math.sin(pitch) + z * Math.cos(pitch)];
};
/** Where a point of the room falls on the picture; k is the number of pixels for a centimetre. */
export function onPlate(v: number[], at: Dot, k: number, eye: Eye): Dot {
  const p = seen(v, eye);
  const f = (k * FAR) / (FAR - p[2]);
  return [at[0] + p[0] * f, at[1] - p[1] * f];
}
/** The red end of the pin, in the room. */
export const pinTip = (s: State, axis: number) => turn(attitude(s), [0, 1, 2].map((i) => (i === axis ? SIDES[axis] / 2 + 5 : 0)));

/** The book with a pin through the axis it was spun about. The end of the pin is red. */
export function drawBook(g: CanvasRenderingContext2D, q: number[], at: Dot, k: number, axis: number, eye: Eye) {
  const h = SIDES.map((x) => x / 2);
  const along = (i: number, r: number) => [0, 1, 2].map((j) => (j === i ? r : 0));
  const put = (v: number[]) => onPlate(turn(q, v), at, k, eye);
  const path = (ps: Dot[]) => (g.beginPath(), ps.forEach((p, j) => (j ? g.lineTo(...p) : g.moveTo(...p))));
  const line = (ps: Dot[], colour: string, width: number) => {
    g.strokeStyle = colour;
    g.lineWidth = width;
    path(ps);
    g.stroke();
  };
  const half = (sign: number) => {
    const end = put(along(axis, sign * (h[axis] + 5)));
    line([put(along(axis, sign * h[axis])), end], "#c9c7c2", k * 0.42);
    if (sign < 0) return;
    g.fillStyle = RED;
    g.beginPath();
    g.arc(...end, k * 1.05, 0, 7);
    g.fill();
  };
  g.lineJoin = g.lineCap = "round";
  const near = seen(turn(q, along(axis, 1)), eye)[2] > 0 ? 1 : -1;
  half(-near);
  for (const i of [0, 1, 2])
    for (const s of [1, -1]) {
      const n = seen(turn(q, along(i, s)), eye);
      // A face is seen only if it looks towards the eye.
      if (n[2] * FAR <= h[i]) continue;
      const [a, b] = [0, 1, 2].filter((x) => x !== i);
      const pt = (u: number, v: number) => put([0, 1, 2].map((j) => (j === i ? s * h[i] : j === a ? u * h[a] : v * h[b])));
      const light = 0.34 + 0.66 * Math.max(0, -0.55 * n[0] + 0.5 * n[1] + 0.67 * n[2]);
      const tone = (r: number, g: number, b: number) => `rgb(${[r, g, b].map((x) => Math.round(x * light)).join()})`;
      g.fillStyle = i === 2 ? (s > 0 ? tone(150, 149, 146) : tone(98, 98, 97)) : i === 1 && s < 0 ? tone(120, 119, 117) : tone(255, 253, 247);
      path([pt(-1, -1), pt(1, -1), pt(1, 1), pt(-1, 1)]);
      g.closePath();
      g.fill();
      if (i === 2) {
        const white = tone(250, 248, 243);
        line([pt(-0.9, -0.85), pt(0.9, -0.85), pt(0.9, 0.85), pt(-0.9, 0.85), pt(-0.9, -0.85)], white, k * 0.16);
        if (s > 0)
          for (const o of [-0.18, 0.18])
            line(Array.from({ length: 37 }, (_, j) => pt(o + 0.3 * Math.cos((j * Math.PI) / 18), 0.45 * Math.sin((j * Math.PI) / 18))), white, k * 0.2);
      } else if (i === 0 || s > 0) for (let j = -2; j <= 2; j++) line([pt(-1, j * 0.33), pt(1, j * 0.33)], tone(188, 186, 180), k * 0.07);
    }
  half(near);
}

/** Makes a canvas as sharp as the screen, and gives its measures in pixels of the page. */
export function sharp(c: HTMLCanvasElement) {
  const d = Math.min(devicePixelRatio || 1, 2);
  const [w, h] = [c.clientWidth, c.clientHeight];
  if (c.width !== Math.round(w * d) || c.height !== Math.round(h * d)) [c.width, c.height] = [Math.round(w * d), Math.round(h * d)];
  const g = c.getContext("2d")!;
  g.setTransform(d, 0, 0, d, 0, 0);
  g.clearRect(0, 0, w, h);
  return { g, w, h, d };
}
/** Lays pictures over one another as light adds up on one photographic plate. */
export function expose(g: CanvasRenderingContext2D, { w, h, d }: { w: number; h: number; d: number }, shots: { alpha: number; draw: (g: CanvasRenderingContext2D) => void }[]) {
  const one = document.createElement("canvas");
  [one.width, one.height] = [Math.round(w * d), Math.round(h * d)];
  const p = one.getContext("2d")!;
  p.setTransform(d, 0, 0, d, 0, 0);
  g.globalCompositeOperation = "lighter";
  for (const s of shots) {
    p.clearRect(0, 0, w, h);
    s.draw(p);
    g.globalAlpha = s.alpha;
    g.drawImage(one, 0, 0, w, h);
  }
  g.globalAlpha = 1;
  g.globalCompositeOperation = "source-over";
}

/** The throw of the opening picture: how long it lasts, and how many times a second it is lit. */
export const THROW = { seconds: 0.72, turns: 3, wide: 24, narrow: 14 };
/** One throw, lit many times. The path is that of gravity, the turning that of a book let go 7° beside its middle axis at three turns a second. */
export function photograph(c: HTMLCanvasElement) {
  const at = sharp(c);
  const { g, w, h } = at;
  if (!w) return;
  const wide = w > 820;
  const n = Math.round(THROW.seconds * (wide ? THROW.wide : THROW.narrow));
  const rise = (9.81 * THROW.seconds ** 2) / 8;
  const metre = (h * (wide ? 0.5 : 0.44)) / rise;
  const [x0, x1] = wide ? [w * 0.1, w * 0.91] : [w * 0.15, w * 0.83];
  let s = letGo(1, 7);
  const shots = [];
  for (let j = 0; j <= n; j++) {
    const t = j / n;
    const q = attitude(s);
    const place = [x0 + (x1 - x0) * t, h * (wide ? 0.8 : 0.86) - 4 * t * (1 - t) * rise * metre] as const;
    shots.push({ alpha: 0.95, draw: (p: CanvasRenderingContext2D) => drawBook(p, q, place, (metre / 100) * (wide ? 1 : 0.9), 1, { yaw: 0.35, pitch: 0.22 }) });
    // Three turns a second are one turn a second in a time three times as long.
    for (let i = 0; i < Math.round((THROW.seconds / n) * THROW.turns / STEP); i++) s = step(s);
  }
  expose(g, at, shots);
}
