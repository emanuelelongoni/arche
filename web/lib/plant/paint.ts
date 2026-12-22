// Marks: how a leaf, a stem and a bud are drawn. Unit leaves stand on (0, 0) and point to (0, -1).
import { clamp, lerp, onCubic, tangent, type Cubic } from "./geometry";

export type Rgb = [number, number, number];

/** The design system's colours, read from the page so that tokens.css stays their only home. */
export function readPalette(el: Element) {
  const css = getComputedStyle(el);
  const get = (name: string): Rgb => {
    const v = css.getPropertyValue(name).trim().replace("#", "");
    const n = parseInt(v.length === 3 ? [...v].map((c) => c + c).join("") : v, 16);
    return [(n >> 16) & 255, (n >> 8) & 255, n & 255];
  };
  return {
    air: get("--air"),
    white: get("--air-2"),
    air3: get("--air-3"),
    air4: get("--air-4"),
    vellum: get("--vellum"),
    ink4: get("--ink-4"),
    ink5: get("--ink-5"),
    moss: get("--moss"),
    mossSoft: get("--moss-soft"),
    sage: get("--sage"),
    canopy: get("--canopy"),
    deep: get("--canopy-deep"),
    tint: get("--canopy-tint"),
    evergreen: get("--evergreen"),
    spring: get("--mastery-learning"),
  };
}
export type Palette = ReturnType<typeof readPalette>;

export const mix = (a: Rgb, b: Rgb, t: number): Rgb => [lerp(a[0], b[0], t), lerp(a[1], b[1], t), lerp(a[2], b[2], t)];
export const css = (c: Rgb, alpha = 1) => `rgba(${c[0] | 0},${c[1] | 0},${c[2] | 0},${alpha})`;

export const SHAPES = {
  leaf: "M0 0C-.34 -.12 -.62 -.44 -.42 -.7C-.3 -.86 -.1 -.93 .02 -1C.12 -.9 .34 -.84 .45 -.66C.6 -.4 .32 -.1 0 0Z",
  bitten: "M0 0C-.34 -.12 -.62 -.44 -.42 -.7C-.3 -.86 -.1 -.93 .02 -1C.1 -.92 .24 -.88 .34 -.8C.2 -.76 .12 -.66 .16 -.57C.08 -.5 .1 -.38 .2 -.35C.22 -.27 .31 -.24 .37 -.25C.26 -.1 .12 -.04 0 0Z",
  lobed: "M0 0C-.12 -.16 -.5 -.06 -.62 -.36C-.5 -.42 -.36 -.44 -.2 -.4C-.38 -.62 -.24 -.88 0 -1C.24 -.88 .38 -.62 .2 -.4C.36 -.44 .5 -.42 .62 -.36C.5 -.06 .12 -.16 0 0Z",
  berry: "M0 -.12C.27 -.12 .42 -.32 .42 -.53C.42 -.77 .22 -.94 0 -.94C-.22 -.94 -.42 -.77 -.42 -.53C-.42 -.32 -.27 -.12 0 -.12Z",
  bud: "M0 0C-.3 -.1 -.42 -.4 -.24 -.7C-.16 -.84 -.05 -.93 0 -1C.05 -.93 .16 -.84 .24 -.7C.42 -.4 .3 -.1 0 0Z",
  veins: "M0 0Q.02 -.5 .01 -.93M0 -.2Q-.18 -.28 -.32 -.44M0 -.2Q.18 -.28 .33 -.42M0 -.42Q-.16 -.5 -.27 -.65M0 -.42Q.16 -.5 .3 -.62M.01 -.62Q-.08 -.68 -.15 -.79M.01 -.62Q.1 -.68 .17 -.77",
  midrib: "M0 0Q.02 -.5 .01 -.9",
  calyx: "M0 -.12L0 .1M-.13 -.98L0 -.9L.13 -.98M0 -.9L0 -1.04",
  sepals: "M0 0C-.02 -.2 -.16 -.3 -.3 -.38M0 0C.02 -.2 .16 -.3 .3 -.38",
} as const;

export interface Look {
  shape: "leaf" | "bitten" | "lobed" | "berry";
  /** Breadth and length relative to a full leaf. */
  wide: number;
  long: number;
  fill: keyof Palette | null;
  line: keyof Palette | null;
  veins: keyof Palette | null;
}

const LOOKS: Record<string, Look> = {
  statement: { shape: "leaf", wide: 0.66, long: 1.12, fill: "canopy", line: null, veins: "tint" },
  definition: { shape: "leaf", wide: 0.86, long: 1.04, fill: "tint", line: "canopy", veins: "sage" },
  proof: { shape: "leaf", wide: 0.3, long: 1.18, fill: "moss", line: null, veins: null },
  example: { shape: "leaf", wide: 0.92, long: 0.72, fill: "spring", line: null, veins: null },
  "refuted-claim": { shape: "bitten", wide: 0.86, long: 1.02, fill: "air", line: "canopy", veins: null },
  witness: { shape: "bitten", wide: 0.84, long: 0.74, fill: "sage", line: null, veins: null },
  problem: { shape: "berry", wide: 0.86, long: 0.74, fill: "vellum", line: "evergreen", veins: null },
};
const OTHER: Look = { shape: "lobed", wide: 0.9, long: 1, fill: "sage", line: null, veins: null };
export const lookOf = (kind: string): Look => LOOKS[kind] ?? OTHER;

/** What the key lists, in the order it lists it. */
export const KEY: { kind: string; name: string }[] = [
  { kind: "statement", name: "Statement" },
  { kind: "definition", name: "Definition" },
  { kind: "proof", name: "Proof" },
  { kind: "example", name: "Example" },
  { kind: "refuted-claim", name: "False claim" },
  { kind: "witness", name: "Witness" },
  { kind: "problem", name: "Problem" },
  { kind: "technique", name: "Technique or comparison" },
];

/** A curve with a breadth that tapers from w0 to w1, in screen pixels. */
export function taper(ctx: CanvasRenderingContext2D, c: Cubic, w0: number, w1: number, from = 0, to = 1) {
  const n = clamp(Math.ceil((Math.abs(c[3].x - c[0].x) + Math.abs(c[3].y - c[0].y)) / 14), 10, 90);
  const right: number[] = [];
  ctx.beginPath();
  for (let i = 0; i <= n; i++) {
    const t = lerp(from, to, i / n);
    const p = onCubic(c, t);
    const d = tangent(c, t);
    const w = lerp(w0, w1, (i / n) ** 0.75) / 2;
    if (i) ctx.lineTo(p.x + d.y * w, p.y - d.x * w);
    else ctx.moveTo(p.x + d.y * w, p.y - d.x * w);
    right.push(p.x - d.y * w, p.y + d.x * w);
  }
  for (let i = n; i >= 0; i--) ctx.lineTo(right[2 * i], right[2 * i + 1]);
  ctx.closePath();
  ctx.fill();
}

/** A curve as a thin line, plain, dashed or dotted, as far as `to` of its way. */
export function hair(ctx: CanvasRenderingContext2D, c: Cubic, colour: Rgb, alpha: number, width: number, dash: boolean | "dots", to = 1) {
  if (to <= 0 || alpha <= 0) return;
  ctx.strokeStyle = css(colour, alpha);
  ctx.lineWidth = width;
  ctx.lineCap = "round";
  ctx.setLineDash(dash === "dots" ? [0.5, 5.5] : dash ? [6, 4.5] : []);
  ctx.beginPath();
  ctx.moveTo(c[0].x, c[0].y);
  if (to >= 1) ctx.bezierCurveTo(c[1].x, c[1].y, c[2].x, c[2].y, c[3].x, c[3].y);
  else for (let i = 1; i <= 16; i++) {
    const p = onCubic(c, (to * i) / 16);
    ctx.lineTo(p.x, p.y);
  }
  ctx.stroke();
  ctx.setLineDash([]);
}

/** A closed curve through points. */
export function closed(points: { x: number; y: number }[]): Path2D {
  const p = new Path2D();
  const n = points.length;
  const mid = (i: number) => ({ x: (points[i % n].x + points[(i + 1) % n].x) / 2, y: (points[i % n].y + points[(i + 1) % n].y) / 2 });
  const s = mid(n - 1);
  p.moveTo(s.x, s.y);
  for (let i = 0; i < n; i++) {
    const m = mid(i);
    p.quadraticCurveTo(points[i].x, points[i].y, m.x, m.y);
  }
  p.closePath();
  return p;
}
