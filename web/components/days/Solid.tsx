"use client";

import { Overpass } from "next/font/google";
import { useEffect, useRef, useState, type PointerEvent } from "react";
import { fold, middle, type V } from "../../lib/days/solid";
import { Stage, type PostProps } from "./Stage";

const plain = Overpass({ subsets: ["latin"], variable: "--day-display", preload: false });
const LIGHT = [0.35, -0.62, 0.7];
interface View {
  part: number;
  yaw: number;
  pitch: number;
}
function draw(canvas: HTMLCanvasElement, { part, yaw, pitch }: View) {
  const r = canvas.getBoundingClientRect();
  if (!r.width) return;
  const D = Math.min(2, devicePixelRatio || 1);
  const [W, H] = [Math.round(r.width * D), Math.round(r.height * D)];
  if (canvas.width !== W || canvas.height !== H) (canvas.width = W), (canvas.height = H);
  const g = canvas.getContext("2d")!;
  g.clearRect(0, 0, W, H);
  const wide = r.width > 820;
  const cards = fold(part);
  const heart = middle(cards.map(middle));
  const reach = Math.max(...cards.flat().map((p) => Math.hypot(p[0] - heart[0], p[1] - heart[1], p[2] - heart[2])));
  const [cs, sn, cp, sp] = [Math.cos(yaw), Math.sin(yaw), Math.cos(pitch), Math.sin(pitch)];
  const seen = (p: V): V => {
    const [x, y, z] = [p[0] - heart[0], p[1] - heart[1], p[2] - heart[2]];
    const [u, v] = [x * cs - y * sn, x * sn + y * cs];
    return [u, v * cp - z * sp, v * sp + z * cp];
  };
  const eye = 14;
  const thrown = (p: V) => [(p[0] * eye) / (eye - p[2]), (p[1] * eye) / (eye - p[2])];
  // As large as the free part of the mat allows, but a closed solid need not fill it.
  const free = [wide ? W - 520 * D : W, H].map((v) => v * 0.86);
  const ends = cards.flat().map((p) => thrown(seen(p)));
  const [xs, ys] = [ends.map((p) => p[0]), ends.map((p) => p[1])];
  const [left, right, top, foot] = [Math.min(...xs), Math.max(...xs), Math.min(...ys), Math.max(...ys)];
  const size = Math.min(free[0] / Math.max(right - left, 4.8), free[1] / Math.max(foot - top, 4.8));
  const [cx, cy] = [(wide ? (W + 480 * D) / 2 : W / 2) - ((left + right) / 2) * size, H / 2 - ((top + foot) / 2) * size];
  const flat = (p: V) => {
    const [x, y] = thrown(p);
    return [cx + x * size, cy + y * size];
  };
  const placed = cards.map((card) => card.map(seen)).sort((a, b) => middle(a)[2] - middle(b)[2]);
  // The shadow on the mat.
  g.fillStyle = "rgba(6,30,28,.32)";
  g.filter = `blur(${10 * D}px)`;
  g.beginPath();
  for (const card of placed) card.forEach((p, i) => { const [x, y] = flat([p[0], p[1], -reach * 0.35]); if (i) g.lineTo(x + 8 * D, y + 16 * D); else g.moveTo(x + 8 * D, y + 16 * D); });
  g.fill();
  g.filter = "none";
  for (const card of placed) {
    const [a, b, c] = card;
    const n = [(b[1] - a[1]) * (c[2] - a[2]) - (b[2] - a[2]) * (c[1] - a[1]), (b[2] - a[2]) * (c[0] - a[0]) - (b[0] - a[0]) * (c[2] - a[2]), (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])];
    const long = Math.hypot(...n);
    const m = middle(card);
    // Folding goes towards the side that the card turns up, so that side becomes the inside.
    const inside = n[0] * -m[0] + n[1] * -m[1] + n[2] * (eye - m[2]) > 0;
    const facing = (inside ? 1 : -1) / long;
    const lit = Math.max(0, (n[0] * LIGHT[0] + n[1] * LIGHT[1] + n[2] * LIGHT[2]) * facing);
    const tone = (inside ? 0.62 : 0.66) + 0.4 * lit;
    const card0 = inside ? [222, 190, 146] : [205, 165, 114];
    g.beginPath();
    card.forEach((p, i) => { const [x, y] = flat(p); if (i) g.lineTo(x, y); else g.moveTo(x, y); });
    g.closePath();
    g.fillStyle = `rgb(${card0.map((v) => Math.min(255, v * tone)).join()})`;
    g.fill();
    g.lineJoin = "round";
    g.strokeStyle = "#7A5A33";
    g.lineWidth = 3.2 * D;
    g.stroke();
    g.strokeStyle = "rgba(255,250,238,.75)";
    g.lineWidth = 1.2 * D;
    g.stroke();
  }
}

export default function Solid({ post }: PostProps) {
  const canvas = useRef<HTMLCanvasElement>(null);
  const [view, setView] = useState<View>({ part: 0.34, yaw: 2.2, pitch: 0.62 });
  const now = useRef(view);
  now.current = view;
  useEffect(() => draw(canvas.current!, view), [view]);
  useEffect(() => {
    // Kept here, since the canvas is heard once more when it leaves the page, and the ref is empty by then.
    const on = canvas.current!;
    const watch = new ResizeObserver(() => draw(on, now.current));
    watch.observe(on);
    return () => watch.disconnect();
  }, []);
  const held = useRef<{ x: number; y: number; pointer: number } | null>(null);
  const drop = (e: PointerEvent) => {
    if (held.current?.pointer === e.pointerId) held.current = null;
  };
  const spin = (dx: number, dy: number) => setView((v) => ({ ...v, yaw: v.yaw + dx, pitch: v.pitch + dy }));
  const closed = view.part === 1;
  return (
    <Stage
      post={post}
      className={plain.variable}
      art={
        <canvas
          ref={canvas}
          tabIndex={0}
          role="img"
          aria-label={closed ? "A solid of twelve pentagons, closed. Turn it by dragging, or with the arrow keys." : `Twelve pentagons of cardboard, joined at their edges and ${view.part ? "partly folded" : "lying flat"}. Turn them by dragging, or with the arrow keys.`}
          onPointerDown={(e) => {
            if (held.current) return;
            held.current = { x: e.clientX, y: e.clientY, pointer: e.pointerId };
            e.currentTarget.setPointerCapture(e.pointerId);
          }}
          onPointerMove={(e) => {
            if (held.current?.pointer !== e.pointerId) return;
            spin((held.current.x - e.clientX) * 0.008, (held.current.y - e.clientY) * -0.008);
            held.current = { x: e.clientX, y: e.clientY, pointer: e.pointerId };
          }}
          onPointerUp={drop}
          onPointerCancel={drop}
          onKeyDown={(e) => {
            const by = { ArrowLeft: [0.12, 0], ArrowRight: [-0.12, 0], ArrowUp: [0, -0.12], ArrowDown: [0, 0.12] }[e.key];
            if (by) e.preventDefault(), spin(by[0], by[1]);
          }}
        />
      }
    >
      <label className="stage__slide">
        <span>Flat</span>
        <input type="range" min="0" max="1" step="0.005" value={view.part} aria-label="How far it is folded" onChange={(e) => setView((v) => ({ ...v, part: Number(e.target.value) }))} />
        <span>Closed</span>
      </label>
      <p className="stage__told" role="status">
        {closed ? "Twelve pentagons and twenty corners. Twenty gaps of 36° make 720°, and that is the sum of the gaps for every convex solid with flat faces." : ""}
      </p>
    </Stage>
  );
}
