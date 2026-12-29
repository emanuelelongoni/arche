"use client";

import { useRef, useState } from "react";
import { Choose, Grip, Scrub } from "../kit";
import { clamp, dec } from "../numbers";
import { angles, bound, long, planeSlope, slopeError, SURFACES, type P } from "./surface";

const SHAPES: { name: string; t: P[] }[] = [
  { name: "Nearly flat", t: [[-0.6, 0], [0.6, 0], [0, 0.1]] },
  { name: "Thin, right angle", t: [[-0.5, -0.4], [0.7, -0.4], [-0.5, -0.3]] },
  { name: "Equal sides", t: [[-0.5, -0.4], [0.5, -0.4], [0, 0.47]] },
];
const xy = ([x, y]: P) => [Math.round((200 + 190 * x) * 10) / 10, Math.round((200 - 190 * y) * 10) / 10];
const path = (t: P[]) => `M${t.map((p) => xy(p).join(" ")).join("L")}`;

/** An arrow from the point p in the direction of the slope, a hundred units long for the slope 1, and cut off where the picture ends. */
function Arrow({ p, s, kind }: { p: P; s: P; kind: "a" | "b" }) {
  const l = long(s);
  if (l < 0.02) return null;
  const [x, y] = xy(p);
  const [ex, ey] = [s[0] / l, -s[1] / l];
  const n = Math.min(100 * l, 170);
  const [u, v] = [x + ex * n, y + ey * n];
  const r = (a: number) => a.toFixed(1);
  return <path className={`hop hop-${kind}`} style={{ strokeWidth: 3 }} d={`M${r(x)} ${r(y)}L${r(u)} ${r(v)}M${r(u - 11 * ex - 6 * ey)} ${r(v - 11 * ey + 6 * ex)}L${r(u)} ${r(v)}L${r(u - 11 * ex + 6 * ey)} ${r(v - 11 * ey - 6 * ex)}`} />;
}

/** The reader's own triangle on a surface: the slope of the plane through three points beside the slope of the surface. */
export default function OwnTriangle() {
  const [k, setK] = useState(0);
  const [t, setT] = useState(SHAPES[0].t);
  const [halved, setHalved] = useState(0);
  const svg = useRef<SVGSVGElement>(null);
  const { u, slope, lines } = SURFACES[k];
  const mid: P = [(t[0][0] + t[1][0] + t[2][0]) / 3, (t[0][1] + t[1][1] + t[2][1]) / 3];
  const small = t.map(([x, y]) => [mid[0] + (x - mid[0]) / 2 ** halved, mid[1] + (y - mid[1]) / 2 ** halved] as P);
  const plane = planeSlope(u, t.map(([x, y]) => [mid[0] + (x - mid[0]) / 2 ** halved, mid[1] + (y - mid[1]) / 2 ** halved]));
  const wrong = slopeError(k, small);
  const corners = angles(t).sort((a, b) => a - b);
  const sine = Math.max(...corners.map((a) => Math.sin((a * Math.PI) / 180)));
  const flat = !plane || corners[2] > 179.4;
  const put = (i: number, x: number, y: number) => {
    setT(t.map((p, j) => (j === i ? [Math.round(clamp(x, -1, 1) * 50) / 50 + 0, Math.round(clamp(y, -1, 1) * 50) / 50 + 0] : p)));
    setHalved(0);
  };
  return (
    <>
      <div>
        <Choose names={SURFACES.map((s) => s.name)} at={k} on={setK} label="The surface" />
      </div>
      <div>
        <Choose names={SHAPES.map((s) => s.name)} at={SHAPES.findIndex((s) => s.t === t)} on={(i) => (setT(SHAPES[i].t), setHalved(0))} label="Triangles to begin with" />
      </div>
      <p>
        Pull the corners. Then halve the whole triangle <Scrub value={halved} min={0} max={6} px={24} label="How often it is halved" on={setHalved} /> {halved === 1 ? "time" : "times"}.
      </p>
      <div className="duo">
        <svg ref={svg} viewBox="0 0 400 400" className="art art--square" role="group" aria-label="The triangle seen from above, with lines of equal height">
          {lines.map((l, i) => (
            <path key={i} className="axis" d={path(l)} style={{ fill: "none", opacity: 0.45 }} />
          ))}
          <path d={`${path(small)}Z`} style={{ fill: "var(--moss)", fillOpacity: 0.35, stroke: "var(--ink)", strokeWidth: 1.4 }} />
          {halved > 0 && <path className="guide" d={`${path(t)}Z`} />}
          <Arrow p={mid} s={slope(mid)} kind="a" />
          {plane && !flat && <Arrow p={mid} s={plane} kind="b" />}
          {t.map((p, i) => {
            const [x, y] = xy(p);
            return <Grip key={i} svg={svg} x={x} y={y} now={p[0]} min={-1} max={1} says={`${dec(p[0])} and ${dec(p[1])}`} kind="a" label={`Corner ${i + 1} of the triangle`} move={(px, py) => put(i, (px - 200) / 190, (200 - py) / 190)} nudge={(d, up) => (up ? put(i, p[0], p[1] + d / 50) : put(i, p[0] + d / 50, p[1]))} />;
          })}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "16em" } as React.CSSProperties}>
          <p className="big">{flat ? "The three corners lie on a line, or almost." : sine < 0.35 ? "Nearly flat, and dangerous." : corners[0] < 15 ? "Thin, and harmless." : "A good triangle."}</p>
          {flat || wrong === null ? (
            <p>Many planes go through three points on a line. If the points lie almost on one, the plane depends on the smallest change of a height.</p>
          ) : (
            <>
              <p>Its angles are {corners.map((a) => `${dec(a, 0)}°`).join(", ")}.</p>
              <p>
                In the triangle the slope of the plane is wrong by up to {dec(wrong, wrong < 0.1 ? 3 : 2)}. The theorem promises at most {dec(bound(k, small), 2)}.
              </p>
              <p>{halved ? "A triangle that keeps its shape becomes better with its size: half as large, half the error. To do harm it must become flatter while it shrinks." : sine < 0.35 && wrong < 0.4 ? "On this surface it happens to do little harm. Another surface, or another direction, may not forgive it." : "The green arrow shows where the surface rises at the middle of the triangle, and the other one where the plane rises. No arrow means level."}</p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
