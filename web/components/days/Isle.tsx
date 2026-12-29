"use client";

import { useEffect, useRef } from "react";
import { onCopy, scaleFor, TURN } from "../../lib/days/isle";
import { Stage, type PostProps } from "./Stage";

/** Smooth hills: where, how wide, how high. */
const HILLS = [[0.3, 0.4, 0.22, 1], [0.56, 0.62, 0.25, 1.05], [0.74, 0.34, 0.17, 0.95], [0.45, 0.26, 0.12, 0.5], [0.86, 0.66, 0.13, 0.6], [0.18, 0.72, 0.12, 0.55], [0.62, 0.2, 0.1, 0.35], [0.36, 0.78, 0.1, 0.4]];
const TINTS = [[205, 224, 222], [221, 234, 230], [238, 241, 222], [221, 231, 205], [196, 214, 172], [160, 187, 136], [122, 155, 102], [84, 119, 72], [58, 88, 50]];
function height(u: number, v: number) {
  let s = -0.34;
  for (const [a, b, r, h] of HILLS) {
    const dx = (u - a) * 1.65;
    const dy = v - b;
    s += h * Math.exp(-(dx * dx + dy * dy) / (r * r));
  }
  return s + 0.035 * Math.sin(u * 31 + v * 9) + 0.03 * Math.sin(v * 37 - u * 13);
}

/** The map without its copy. Heights are computed at every fourth pixel and filled in between. */
function survey(W: number, H: number, density: number) {
  const map = document.createElement("canvas");
  map.width = W;
  map.height = H;
  const g = map.getContext("2d")!;
  const image = g.createImageData(W, H);
  const d = image.data;
  const step = 4;
  const nx = Math.ceil(W / step) + 2;
  const grid = new Float32Array(nx * (Math.ceil(H / step) + 2));
  for (let k = 0; k < grid.length; k++) grid[k] = height(((k % nx) * step) / W, (Math.floor(k / nx) * step) / H);
  const above = new Int16Array(W);
  for (let y = 0; y < H; y++) {
    const j = Math.floor(y / step);
    const q = (y % step) / step;
    let left = 0;
    for (let x = 0; x < W; x++) {
      const k = j * nx + Math.floor(x / step);
      const p = (x % step) / step;
      const h = (grid[k] * (1 - p) + grid[k + 1] * p) * (1 - q) + (grid[k + nx] * (1 - p) + grid[k + nx + 1] * p) * q;
      const line = Math.floor(h * 24);
      const edge = (y > 0 && above[x] !== line) || (x > 0 && left !== line);
      left = above[x] = line;
      const tint = TINTS[h < -0.17 ? 0 : h < 0 ? 1 : Math.min(8, 2 + Math.floor(h * 6.2))];
      const shade = edge ? (h < 0 ? 0.95 : 0.86) : 1;
      const i = (y * W + x) * 4;
      d[i] = tint[0] * shade;
      d[i + 1] = tint[1] * shade;
      d[i + 2] = tint[2] * shade;
      d[i + 3] = 255;
    }
  }
  g.putImageData(image, 0, 0);
  g.strokeStyle = "rgba(33,51,40,.55)";
  g.lineWidth = 2 * density;
  g.strokeRect(density, density, W - 2 * density, H - 2 * density);
  return map;
}

function lay(canvas: HTMLCanvasElement) {
  const g = canvas.getContext("2d")!;
  let W = 0;
  let H = 0;
  let D = 1;
  let map: HTMLCanvasElement;
  // The middle of the copy, as parts of the width and the height.
  let at = canvas.clientWidth > 820 ? [0.68, 0.46] : [0.5, 0.5];
  const draw = () => {
    // The copy stays on the map.
    const scale = scaleFor(W, H);
    const COS = scale * Math.cos(TURN);
    const SIN = scale * Math.sin(TURN);
    const hx = (W * Math.abs(COS) + H * Math.abs(SIN)) / 2 + 4;
    const hy = (W * Math.abs(SIN) + H * Math.abs(COS)) / 2 + 4;
    const X = Math.min(W - hx, Math.max(hx, at[0] * W));
    const Y = Math.min(H - hy, Math.max(hy, at[1] * H));
    at = [X / W, Y / H];
    canvas.dataset.at = at.map((v) => v.toFixed(4)).join(" ");
    const e = X - (COS * W - SIN * H) / 2;
    const f = Y - (SIN * W + COS * H) / 2;
    g.setTransform(1, 0, 0, 1, 0, 0);
    g.drawImage(map, 0, 0);
    const once = new DOMMatrix([COS, SIN, -SIN, COS, e, f]);
    let m = new DOMMatrix();
    for (let i = 0; i < 7; i++) {
      m = m.multiply(once);
      g.setTransform(m);
      g.shadowColor = "rgba(21,36,27,.35)";
      g.shadowBlur = 22 * D * scale ** i;
      g.shadowOffsetY = 8 * D * scale ** i;
      g.drawImage(map, 0, 0);
      g.shadowColor = "transparent";
    }
    // The point p that is its own image: p = Ap + t.
    const a = 1 - COS;
    const det = a * a + SIN * SIN;
    const x = (a * e - SIN * f) / det;
    const y = (SIN * e + a * f) / det;
    g.setTransform(1, 0, 0, 1, 0, 0);
    g.beginPath();
    g.arc(x, y, 9 * D, 0, 7);
    g.lineWidth = 3 * D;
    g.strokeStyle = "#fff";
    g.stroke();
    g.beginPath();
    g.arc(x, y, 4.5 * D, 0, 7);
    g.fillStyle = "#B4232A";
    g.fill();
  };
  const size = () => {
    const r = canvas.getBoundingClientRect();
    if (!r.width) return;
    D = Math.min(2, devicePixelRatio || 1);
    const w = Math.round(r.width * D);
    const h = Math.round(r.height * D);
    if (w === W && h === H) return;
    W = canvas.width = w;
    H = canvas.height = h;
    map = survey(W, H, D);
    draw();
  };
  const watch = new ResizeObserver(size);
  watch.observe(canvas);
  size();
  let grab: { id: number; x: number; y: number } | null = null;
  const point = (e: { clientX: number; clientY: number }) => {
    const r = canvas.getBoundingClientRect();
    return [(e.clientX - r.left) / r.width, (e.clientY - r.top) / r.height];
  };
  const holds = ([x, y]: number[]) => onCopy((x - at[0]) * W, (y - at[1]) * H, W, H);
  canvas.onpointerdown = (e) => {
    if (grab) return;
    const p = point(e);
    if (!holds(p)) {
      // A finger beside the copy scrolls the page. A mouse fetches the copy.
      if (e.pointerType === "touch") return;
      at = p;
    }
    grab = { id: e.pointerId, x: at[0] - p[0], y: at[1] - p[1] };
    canvas.setPointerCapture(e.pointerId);
    draw();
  };
  canvas.onpointermove = (e) => {
    if (grab?.id !== e.pointerId) return;
    const p = point(e);
    at = [p[0] + grab.x, p[1] + grab.y];
    draw();
  };
  canvas.onpointerup = canvas.onpointercancel = (e) => {
    if (grab?.id === e.pointerId) grab = null;
  };
  // A finger on the copy moves it, up and down too, and does not scroll the page.
  const hold = (e: TouchEvent) => (grab || holds(point(e.changedTouches[0]))) && e.cancelable && e.preventDefault();
  canvas.addEventListener("touchstart", hold, { passive: false });
  canvas.onkeydown = (e) => {
    const by = { ArrowLeft: [-1, 0], ArrowRight: [1, 0], ArrowUp: [0, -1], ArrowDown: [0, 1] }[e.key];
    if (!by) return;
    e.preventDefault();
    at = [at[0] + by[0] * 0.02, at[1] + by[1] * 0.03];
    draw();
  };
  return () => (watch.disconnect(), canvas.removeEventListener("touchstart", hold));
}

export default function Isle({ post }: PostProps) {
  const canvas = useRef<HTMLCanvasElement>(null);
  useEffect(() => lay(canvas.current!), []);
  return (
    <Stage
      post={post}
      art={<canvas ref={canvas} tabIndex={0} role="img" aria-label="A map of an island, with a smaller, turned copy of the same map lying on it. Drag the copy, or move it with the arrow keys." />}
    />
  );
}
