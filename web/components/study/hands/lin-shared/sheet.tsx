import type { ReactNode, RefObject } from "react";
import { Grip } from "../kit";
import { clamp } from "../numbers";
import "./sheet.css";

export type P2 = [number, number];
export const [CX, CY] = [240, 210];

/** A sheet of the plane with (0, 0) in the middle, where one step is `s` wide. With `svg` it holds points to pull, and so it is a group: an image would hide them from a screen reader. `net` are two vectors whose multiples are drawn as lines. */
export function Sheet({ svg, s, net, label, children }: { svg?: RefObject<SVGSVGElement | null>; s: number; net?: [P2, P2] | null; label: string; children: ReactNode }) {
  return (
    <svg ref={svg} viewBox="0 0 480 420" className="art art--square sheet2" role={svg ? "group" : "img"} aria-label={label}>
      <svg x={0} y={0} width={480} height={420} viewBox="0 0 480 420" overflow="hidden">
        {lattice([[1, 0], [0, 1]], s).map((d) => (
          <path key={d} d={d} className="sheet2__fine" />
        ))}
        {net && lattice(net, s).map((d, i) => <path key={i} d={d} className="sheet2__net" />)}
        <path d={`M0 ${CY}H480M${CX} 0V420`} className="axis" />
      </svg>
      {children}
    </svg>
  );
}
/** The lines through the multiples of each vector in the direction of the other, as far as the sheet goes. */
function lattice([a, b]: [P2, P2], s: number) {
  const out: string[] = [];
  const [la, lb] = [Math.hypot(...a), Math.hypot(...b)];
  const area = Math.abs(a[0] * b[1] - a[1] * b[0]);
  if (!la || !lb) return out;
  const far = 330 / s;
  const lines = (step: P2, along: P2, l: number, count: number) => {
    const u = (far * 1.1) / l;
    for (let i = -count; i <= count; i++) {
      const [x, y] = [step[0] * i, step[1] * i];
      out.push(`M${to([x - along[0] * u * 2, y - along[1] * u * 2], s)}L${to([x + along[0] * u * 2, y + along[1] * u * 2], s)}`);
    }
  };
  // Vectors on one line give this line alone.
  lines(a, b, lb, area ? Math.min(40, Math.ceil((far * lb) / area)) : 0);
  if (area) lines(b, a, la, Math.min(40, Math.ceil((far * la) / area)));
  return out;
}
export const to = ([x, y]: P2, s: number) => `${(CX + x * s).toFixed(1)} ${(CY - y * s).toFixed(1)}`;

/** An arrow from (0, 0), or from another point. */
export function Arrow({ v, from = [0, 0], s, kind, thin }: { v: P2; from?: P2; s: number; kind: "a" | "b" | "c"; thin?: boolean }) {
  const [x, y] = [v[0] - from[0], v[1] - from[1]];
  const l = Math.hypot(x, y) * s;
  if (l < 1) return null;
  const [ex, ey] = [CX + v[0] * s, CY - v[1] * s];
  const [ux, uy] = [(x * s) / l, (-y * s) / l];
  const h = Math.min(12, l / 2);
  return (
    <g className={`ray ray-${kind}${thin ? " ray--thin" : ""}`}>
      <path d={`M${to(from, s)}L${ex} ${ey}`} />
      <path d={`M${ex - ux * h - uy * h * 0.5} ${ey - uy * h + ux * h * 0.5}L${ex} ${ey}L${ex - ux * h + uy * h * 0.5} ${ey - uy * h - ux * h * 0.5}`} />
    </g>
  );
}

/** The tip of a vector, which the reader pulls from one whole point to the next. */
export function Tip({ svg, v, s, kind, name, most = 4, on }: { svg: RefObject<SVGSVGElement | null>; v: P2; s: number; kind: "a" | "b"; name: string; most?: number; on: (v: P2) => void }) {
  const put = (x: number, y: number) => {
    const n: P2 = [clamp(Math.round(x), -most, most) || 0, clamp(Math.round(y), -most, most) || 0];
    if (n[0] !== v[0] || n[1] !== v[1]) on(n);
  };
  return <Grip svg={svg} x={CX + v[0] * s} y={CY - v[1] * s} now={v[0]} min={-most} max={most} says={`${v[0]} and ${v[1]}`} kind={kind} label={name} move={(x, y) => put((x - CX) / s, (CY - y) / s)} nudge={(d, upright) => (upright ? put(v[0], v[1] + d) : put(v[0] + d, v[1]))} />;
}

/** A name beside the end of a vector, on the side away from (0, 0), or in the direction `side`. */
export function Name({ v, s, children, off = 24, side = v }: { v: P2; s: number; children: ReactNode; off?: number; side?: P2 }) {
  const l = Math.hypot(...side) || 1;
  const [x, y] = Math.hypot(...side) ? side : [-0.7, -0.7];
  return (
    <text x={CX + v[0] * s + (x / l) * off} y={CY - v[1] * s - (y / l) * off + 7} className="cap">
      {children}
    </text>
  );
}
