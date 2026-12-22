// The look of a stroke: its outline as a path, thicker where the pencil pressed.
import { getStroke } from "perfect-freehand";
import type { Pt, Stroke } from "./store";

export const INK = { ink: "var(--ink)", canopy: "var(--canopy)", clay: "var(--miss)" } as const;

export function outline(pts: Pt[], size: number, tool: Stroke["tool"] = "pen", done = true): string {
  const even = tool === "marker" || pts.every((p) => p[2] === pts[0][2]);
  const ring = getStroke(pts, {
    size: tool === "marker" ? size * 6 : size,
    thinning: tool === "marker" ? 0 : 0.55,
    smoothing: 0.5,
    streamline: 0.38,
    simulatePressure: even && tool === "pen",
    last: done,
  });
  if (ring.length < 3) return "";
  const n = (v: number) => v.toFixed(2);
  let d = `M${n(ring[0][0])} ${n(ring[0][1])}Q`;
  for (let i = 0; i < ring.length; i++) {
    const [x, y] = ring[i];
    const [u, v] = ring[(i + 1) % ring.length];
    d += `${n(x)} ${n(y)} ${n((x + u) / 2)} ${n((y + v) / 2)} `;
  }
  return `${d}Z`;
}

export function boundsOf(strokes: { pts: Pt[] }[]): { x: number; y: number; w: number; h: number } | null {
  let [x0, y0, x1, y1] = [Infinity, Infinity, -Infinity, -Infinity];
  for (const s of strokes)
    for (const [x, y] of s.pts) {
      x0 = Math.min(x0, x);
      y0 = Math.min(y0, y);
      x1 = Math.max(x1, x);
      y1 = Math.max(y1, y);
    }
  return x0 === Infinity ? null : { x: x0, y: y0, w: x1 - x0, h: y1 - y0 };
}
