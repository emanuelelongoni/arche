"use client";

import { useMemo, useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { FILMS, granted, grants } from "./maps";
import "./mapping.css";

const [CX, CY, UX, UY] = [320, 150, 70, 46];
const [L, W, T] = [80, 480, 346];
const X = (x: number) => CX + UX * x;
const Y = (y: number) => CY - UY * y;
const STEPS = 200;

/** A film of functions on the line, one wish, and the times at which the picture grants it. */
export default function Wishes() {
  const [film, setFilm] = useState(0);
  const [line, setLine] = useState(0);
  const [box, setBox] = useState({ a: 1, b: 3, c: -1, d: 1.2 });
  const [u, setU] = useState(70);
  const svg = useRef<SVGSVGElement>(null);
  const t = u / STEPS;
  const wish = { ...box, line: line > 0 };
  const { runs, zero, before, after } = useMemo(() => granted(film, { ...box, line: line > 0 }), [film, box, line]);
  const edge = zero && !(before && after);
  const half = (v: number) => Math.round(v * 10) / 10;
  const corner = (low: boolean, x: number, y: number) =>
    setBox((o) => (low ? { ...o, a: half(clamp(x, -4, o.b)), c: half(clamp(y, -3, o.d - 0.2)) } : { ...o, b: half(clamp(x, o.a, 4)), d: half(clamp(y, o.c + 0.2, 3)) }));
  const time = (v: number) => setU(clamp(Math.round(v), -STEPS, STEPS));
  const [x0, x1] = line ? [-4.4, 4.4] : [box.a, box.b];
  const place = (v: number) => L + (W * (v + 1)) / 2;
  const f = FILMS[film].at(t);
  const pts = [...Array.from({ length: 353 }, (_, k) => -4.4 + k / 40), t, -t].sort((a, b) => a - b);
  const now = grants(film, t, wish);
  return (
    <>
      <p>The wish: over the places of the shaded box the graph stays between its lower and its upper edge. Move the box by its corners, and move the time.</p>
      <Choose names={FILMS.map((g) => g.name)} at={film} on={setFilm} label="The film" />
      <div>
        <Choose names={["a compact set of places", "all places of the line"]} at={line} on={setLine} label="The places" />
      </div>
      <svg ref={svg} viewBox="0 0 640 385" className="art maps" role="group" aria-label="The graph at one time, the wish as a box, and the times that grant it">
        <defs>
          <clipPath id="maps-wishes">
            <rect x="12" y="6" width="616" height="290" />
          </clipPath>
        </defs>
        <path className="frame" d={`M12 ${CY}H628M${CX} 6V296`} />
        <rect className="wash" x={X(x0)} y={Y(box.d)} width={Math.max(X(x1) - X(x0), 3)} height={Y(box.c) - Y(box.d)} />
        <g clipPath="url(#maps-wishes)">
          <path className={now ? "mine" : "walk"} d={`M${pts.map((p) => `${X(p).toFixed(1)} ${clamp(Y(f(p)), -40, 340).toFixed(1)}`).join("L")}`} />
        </g>
        <Grip svg={svg} x={line ? X(-3) : X(box.a)} y={Y(box.c)} now={box.c} min={-3} max={3} says={`left ${dec(box.a, 1)}, lower ${dec(box.c, 1)}`} kind="a" label="Lower left corner of the box" move={(p, q) => corner(true, line ? box.a : (p - CX) / UX, (CY - q) / UY)} nudge={(d, up) => corner(true, box.a + (up ? 0 : d / 10), box.c + (up ? d / 10 : 0))} />
        <Grip svg={svg} x={line ? X(3) : X(box.b)} y={Y(box.d)} now={box.d} min={-3} max={3} says={`right ${dec(box.b, 1)}, upper ${dec(box.d, 1)}`} kind="a" label="Upper right corner of the box" move={(p, q) => corner(false, line ? box.b : (p - CX) / UX, (CY - q) / UY)} nudge={(d, up) => corner(false, box.b + (up ? 0 : d / 10), box.d + (up ? d / 10 : 0))} />
        <path className="frame" d={`M${L} ${T}H${L + W}`} />
        {runs.map(([p, q]) => (
          <path key={p} className="mine thick" d={`M${place(p)} ${T}H${Math.max(place(q), place(p) + 2)}`} />
        ))}
        {edge && <circle className="pt" cx={place(0)} cy={T} r="5" />}
        <text x={L} y={T + 32}>−1</text>
        <text x={L + W / 2} y={T + 32}>0</text>
        <text x={L + W} y={T + 32}>1</text>
        <Grip svg={svg} x={place(t)} y={T} now={t} min={-1} max={1} says={`the time ${dec(t)}`} kind="b" label="The time" move={(p) => time(((p - L) / W) * 2 * STEPS - STEPS)} nudge={(d) => time(u + d * 2)} />
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7em" } as React.CSSProperties}>
        <p className="big">At the time {dec(t)} the picture {now ? "grants the wish" : "does not grant the wish"}.</p>
        <p>{edge ? `${runs.length ? "The thick line and the dot show the times that grant it." : "Of the times from −1 to 1 only the time 0 grants it."} The dot has no neighbours ${before ? "after" : after ? "before" : "on either side"}: just ${before ? "after" : after ? "before" : "before and just after"} the time 0 the wish is not granted.` : runs.length ? "The thick line shows the times that grant it. Around each of them there are others." : "At no time from −1 to 1 is this wish granted."}</p>
      </div>
    </>
  );
}
