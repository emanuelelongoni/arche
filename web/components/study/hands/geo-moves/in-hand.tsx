"use client";

import { useRef } from "react";
import { Choose, Grip, Scrub, kept } from "../kit";
import { clamp } from "../numbers";
import { q } from "../geo-affine/exact";
import { Rat, two } from "../geo-affine/plane";
import { SOLIDS, middles, poles, solid, turned, type P3, type Solid } from "./solids";
import "./moves.css";

const own = kept({ at: 1, yaw: 25, pitch: 20, over: 0, quarter: 0 });
const OVER = ["corner", "edge", "face"] as const;
const PLACE = ["over a corner", "over an edge", "over a face"];
const S = 210;
const R = 175;
const DUALS = SOLIDS.map((s) => solid(middles(s.solid)));
/** An edge that stands far from the axis, so that one sees it go. */
const far = (s: Solid, axis: P3) => {
  const off = (i: number) => 1 - (s.corners[i][0] * axis[0] + s.corners[i][1] * axis[1] + s.corners[i][2] * axis[2]) ** 2;
  const score = ([i, j]: [number, number]) => Math.min(off(i), off(j)) + 0.1 * (s.corners[i][2] + s.corners[j][2]);
  return s.edges.reduce((best, e) => (score(e) > score(best) + 1e-9 ? e : best));
};
const lower = (s: string) => (/^[aeio]/.test(s) ? "an " : "a ") + s;

/** A regular solid to turn in the hand: with the centres of its faces (`dual`), or with the turns about one of its axes (`turns`). */
export default function InHand({ show = "dual" }: { show?: "dual" | "turns" }) {
  const { at, yaw, pitch, over, quarter } = own.use();
  const svg = useRef<SVGSVGElement>(null);
  const s = SOLIDS[at];
  const look = (p: P3): P3 => turned(turned(p, [0, 1, 0], yaw), [1, 0, 0], pitch);
  const pole = poles(at, OVER[over]);
  const step = clamp(quarter, 0, 4 * pole.order);
  const angle = show === "turns" ? (step * 90) / pole.order : 0;
  const place = (p: P3) => look(angle ? turned(p, pole.axis, angle) : p);
  const xy = (p: P3) => `${(S + R * p[0]).toFixed(1)} ${(S - R * p[1]).toFixed(1)}`;
  const mean = (v: P3[]) => [0, 1, 2].map((i) => v.reduce((t, x) => t + x[i], 0) / v.length) as P3;
  const draw = (t: Solid, is: string) => {
    const c = t.corners.map(place);
    const front = t.faces.map((f) => mean(f.map((i) => c[i]))[2] > 1e-6);
    const edge = (e: [number, number]) => t.faces.some((f, i) => front[i] && f.includes(e[0]) && f.includes(e[1]));
    return (
      <>
        {t.edges.filter((e) => !edge(e)).map((e) => (
          <path key={String(e)} className="geo-line" data-is="dash" d={`M${e.map((i) => xy(c[i])).join("L")}`} />
        ))}
        {t.faces.map((f, i) => front[i] && <path key={i} className="geo-face" data-is={is} d={`M${f.map((j) => xy(c[j])).join("L")}Z`} />)}
        {t.edges.filter(edge).map((e) => (
          <path key={String(e)} className="geo-line" data-is={is === "over" ? "other" : undefined} d={`M${e.map((i) => xy(c[i])).join("L")}`} />
        ))}
      </>
    );
  };
  const e = 2 * s.solid.edges.length;
  const [a, b] = far(s.solid, pole.axis).map((i) => place(s.solid.corners[i]));
  const fits = step % 4 === 0;
  const hand: P3 = [Math.sin((yaw * Math.PI) / 180), Math.sin((-pitch * Math.PI) / 180), 0];
  const put = (y: number, p: number) => own.set({ yaw: clamp(Math.round(y / 5) * 5, -75, 75), pitch: clamp(Math.round(p / 5) * 5, -75, 75) });
  const deg = (v: number) => (Math.asin(clamp(v / R, -1, 1)) * 180) / Math.PI;
  const d = SOLIDS.find((x) => x.p === s.q && x.q === s.p)!;
  const other = (["corner", "edge", "face"] as const).map((o) => poles(at, o));
  return (
    <>
      <p>
        {show === "dual" ? (
          "Pull the orange point, and the solid turns in your hand. Inside, the centres of its faces are joined."
        ) : (
          <>
            Now turn the solid about an axis, by <Scrub value={step} min={0} max={4 * pole.order} px={11} label="How far the solid is turned" show={(v) => <Rat v={q(90 * v, pole.order)} />} on={(quarter) => own.set({ quarter })} /> degrees. When does it lie as before?
          </>
        )}
      </p>
      <Choose names={SOLIDS.map((x) => x.name)} at={at} on={(at) => own.set({ at, quarter: 0 })} label="The solid" />
      {show === "turns" && <Choose names={PLACE} at={over} on={(over) => own.set({ over, quarter: 0 })} label="The end of the axis" />}
      <div className="duo">
        <svg ref={svg} viewBox="0 0 420 420" className="art art--square" role="group" aria-label={`${lower(s.name)}, seen from outside`}>
          <circle className="geo-round" strokeDasharray="2 8" cx={S} cy={S} r={R + 8} />
          {show === "dual" && draw(DUALS[at], "over")}
          {draw(s.solid, "")}
          {show === "turns" && (
            <>
              <path className="geo-line" data-is="goal" d={`M${xy(look(pole.axis.map((x) => 1.17 * x) as P3))}L${xy(look(pole.axis.map((x) => -1.17 * x) as P3))}`} />
              <path className="geo-line" data-is="other" strokeWidth={5} d={`M${xy(a)}L${xy(b)}`} />
              <circle className="geo-tip" data-is="other" cx={two(S + R * b[0])} cy={two(S - R * b[1])} r={8} />
            </>
          )}
          <Grip svg={svg} x={two(S + (R + 8) * hand[0])} y={two(S + (R + 8) * hand[1])} now={yaw} min={-75} max={75} says={`${yaw} degrees to the side, ${-pitch} upwards`} kind="b" label="Turn the solid in the hand" move={(x, y) => put(deg(x - S), -deg(y - S))} nudge={(n, up) => (up ? put(yaw, pitch + 5 * n) : put(yaw + 5 * n, pitch))} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "17em" } as React.CSSProperties}>
          {show === "dual" ? (
            <>
              <p className="big">In {lower(s.name)} sits {lower(d.name)}.</p>
              <p>
                {s.solid.corners.length} corners, {s.solid.edges.length} edges and {s.solid.faces.length} faces outside, and {d.solid.corners.length}, {d.solid.edges.length} and {d.solid.faces.length} inside.
              </p>
              <p>Round each corner outside {s.q} faces meet. Their centres are the {s.q} corners of one face inside.</p>
            </>
          ) : (
            <>
              <p className="big">{step === 0 || step === 4 * pole.order ? "Nothing has moved." : fits ? "It lies as before." : "Now it does not fit."}</p>
              <p>
                {fits && step % (4 * pole.order) ? "Only the orange edge shows that something has happened. " : ""}
                {pole.order} turns leave this end of the axis alone, the one by 0° included, and {pole.many} ends are of this sort: {e} : {pole.order}.
              </p>
              <p>
                Each axis has two ends. So over all corners, edges and faces there are {other.map((o) => (o.many * (o.order - 1)) / 2).join(" + ")} turns, and with the one by 0° this makes {e}.
              </p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
