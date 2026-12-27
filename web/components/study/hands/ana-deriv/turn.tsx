"use client";

import { useMemo, useRef, useState } from "react";
import { Choose, Grip, Scrub } from "../kit";
import { clamp, dec } from "../numbers";
import { ROADS, chord, ends, moment, place } from "./chords";
import "./deriv.css";

const MS = Array.from({ length: 1601 }, (_, i) => i / 800);
const FIRST = [0.4, 2];

/** The reader turns the chord from the tangent at one end to the tangent at the other. Its slope skips nothing. */
export default function Turn() {
  const [i, setI] = useState(0);
  const [m, setM] = useState(0.5);
  const [c, setC] = useState(FIRST[0]);
  const svg = useRef<SVGSVGElement>(null);
  const r = ROADS[i];
  const [from, to] = [r.slope(r.a), r.slope(r.b)];
  const [bottom, top] = [Math.min(from, to), Math.max(from, to)];
  const see = useMemo(() => {
    const xs = Array.from({ length: 601 }, (_, j) => r.a + ((r.b - r.a) * j) / 600);
    const ys = xs.map(r.f);
    const ss = MS.map((t) => chord(r, t));
    return { xs, ys, ss, y: [Math.min(...ys), Math.max(...ys)], s: [Math.min(...ss), Math.max(...ss)] };
  }, [r]);
  const X = (x: number) => 40 + ((x - r.a) / (r.b - r.a)) * 380;
  const Y = (y: number) => 380 - ((y - see.y[0]) / (see.y[1] - see.y[0])) * 280;
  const T = (t: number) => 50 + t * 185;
  const V = (s: number) => 390 - ((s - see.s[0]) / (see.s[1] - see.s[0])) * 300;
  const [x, y] = ends(r, m);
  const s = chord(r, m);
  const t = place(r, m);
  const when = moment(r, c);
  const where = place(r, when);
  const long = (at: number, slope: number, l: number, h: number) => `M${X(at - l)} ${Y(r.f(at) - slope * l)}L${X(at + h)} ${Y(r.f(at) + slope * h)}`;
  const w = (r.b - r.a) / 8;
  const put = (v: number) => setC(clamp(Math.round(v * 20) / 20, Math.ceil(bottom * 20) / 20, Math.floor(top * 20) / 20));
  const phase = m === 0 ? "the tangent at the left end" : m === 2 ? "the tangent at the right end" : m < 1 ? "a chord from the left end" : m === 1 ? "the chord from end to end" : "a chord to the right end";
  return (
    <>
      <p>
        Turn the chord: <Scrub value={m} min={0} max={2} step={0.05} px={10} show={(v) => dec(v, 2)} label="How far the chord has turned" on={setM} /> of 2. Now it is {phase}. In the right picture you can pull the height <i>c</i>.
      </p>
      <Choose names={ROADS.map((q) => q.name)} at={i} on={(j) => (setI(j), setC(FIRST[j]), setM(0.5))} label="The road" />
      <div className="duo duo--even">
        <svg viewBox="0 0 460 460" className="art art--square" role="img" aria-label="The road, the chord, and a tangent with the slope of the chord">
          <path className="hop hop-a thin" d={`M${see.xs.map((v, j) => `${X(v).toFixed(1)} ${Y(see.ys[j]).toFixed(1)}`).join("L")}`} />
          <path className="touch" d={long(t, s, w, w)} />
          <path className="hop hop-b" d={x === y ? long(x, s, x === r.a ? 0 : 2 * w, x === r.a ? 2 * w : 0) : `M${X(x)} ${Y(r.f(x))}L${X(y)} ${Y(r.f(y))}`} />
          <circle className="dot-b" cx={X(x)} cy={Y(r.f(x))} r={6} />
          <circle className="dot-b" cx={X(y)} cy={Y(r.f(y))} r={6} />
          <circle className="found" cx={X(t)} cy={Y(r.f(t))} r={6} />
        </svg>
        <svg ref={svg} viewBox="0 0 460 460" className="art art--square" role="group" aria-label="The slope of the chord while it turns">
          <path className="axis" d={`M${T(0)} 420V60`} />
          <path className="goal" d={`M${T(0)} ${V(c)}H${T(2)}`} />
          <path className="hop hop-a thin" d={`M${MS.map((q, j) => `${T(q).toFixed(1)} ${V(see.ss[j]).toFixed(1)}`).join("L")}`} />
          <path className="guide" d={`M${T(m)} 420V${V(s)}`} />
          <circle className="dot-b" cx={T(m)} cy={V(s)} r={7} />
          <circle className="found" cx={T(when)} cy={V(c)} r={7} />
          <text x={T(0)} y={446} textAnchor="middle">0</text>
          <text x={T(1)} y={446} textAnchor="middle">1</text>
          <text x={T(2)} y={446} textAnchor="middle">2</text>
          <Grip svg={svg} x={T(2) + 18} y={V(c)} now={c} min={Math.ceil(bottom * 20) / 20} max={Math.floor(top * 20) / 20} kind="b" label="The slope c" move={(_, v) => put(see.s[0] + ((390 - v) / 300) * (see.s[1] - see.s[0]))} nudge={(d) => put(c + d / 20)} />
        </svg>
      </div>
      <p className="cap">Left the road and the chord. Right the slope of the chord, from the tangent at the left end (0) to the tangent at the right end (2).</p>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9.5em" } as React.CSSProperties}>
        <p>
          The {m === 0 || m === 2 ? "tangent" : "chord"} has the slope {dec(s, 2)}.{" "}
          {m > 0 && m < 2 && <>At {dec(t, 3)}, between its ends, the road has the same slope.</>}
        </p>
        <p className="big">On its way from {dec(from, 2)} to {dec(to, 2)} it passes your <i>c</i> = {dec(c, 2)}, first at {dec(when, 2)}.</p>
        <p>So the road has the slope {dec(c, 2)} somewhere, for example at {dec(where, 3)}.{i === 1 && " Near its start the slope of the road swings for ever between about −1 and about 3. The slope of the chord knows nothing of this: there it comes to rest at 1."}</p>
      </div>
    </>
  );
}
