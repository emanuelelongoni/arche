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

/** A family of functions on the line, one wish, and the times at which the picture grants it. */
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
  const one = !line && box.a === box.b;
  // A run that is too short to be seen beside its hollow ends gets a stroke above the line, and its bounds are said in words.
  const short = runs.filter(([p, q]) => place(q) - place(p) < 10);
  const long = runs.filter(([p, q]) => place(q) - place(p) >= 10);
  const span = ([p, q]: [number, number]) => {
    const [from, to] = [grants(film, p, wish), grants(film, q, wish)];
    if (from && to) return `from about ${dec(p, 5)} to about ${dec(q, 5)}, both included`;
    if (from) return `from ${dec(p, 5)}, which is included, to about ${dec(q, 5)}, which is not`;
    if (to) return `above about ${dec(p, 5)}, up to and including ${dec(q, 5)}`;
    return `strictly between about ${dec(p, 5)} and ${dec(q, 5)}`;
  };
  const ends = [...new Set(long.flat())].filter((p) => !grants(film, p, wish));
  return (
    <>
      <p>{one ? "The wish tests just the marked place: there the graph stays between the ends of the upright line." : "The wish: over the places of the shaded box the graph stays between its lower and its upper edge."} Move the box by its corners, and move the time.</p>
      <Choose names={FILMS.map((g) => g.name)} at={film} on={setFilm} label="The family" />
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
        {one ? <path className="thin" d={`M${X(x0)} ${Y(box.d)}V${Y(box.c)}`} /> : <rect className="wash" x={X(x0)} y={Y(box.d)} width={X(x1) - X(x0)} height={Y(box.c) - Y(box.d)} />}
        <g clipPath="url(#maps-wishes)">
          <path className={now ? "mine" : "walk"} d={`M${pts.map((p) => `${X(p).toFixed(1)} ${clamp(Y(f(p)), -40, 340).toFixed(1)}`).join("L")}`} />
        </g>
        <Grip svg={svg} x={line ? X(-3) : X(box.a)} y={Y(box.c)} now={box.c} min={-3} max={3} says={line ? `all places, lower bound ${dec(box.c, 1)}` : `left ${dec(box.a, 1)}, lower ${dec(box.c, 1)}`} kind="a" label="Lower left corner of the box" move={(p, q) => corner(true, line ? box.a : (p - CX) / UX, (CY - q) / UY)} nudge={(d, up) => corner(true, box.a + (up || line ? 0 : d / 10), box.c + (up ? d / 10 : 0))} />
        <Grip svg={svg} x={line ? X(3) : X(box.b)} y={Y(box.d)} now={box.d} min={-3} max={3} says={line ? `all places, upper bound ${dec(box.d, 1)}` : `right ${dec(box.b, 1)}, upper ${dec(box.d, 1)}`} kind="a" label="Upper right corner of the box" move={(p, q) => corner(false, line ? box.b : (p - CX) / UX, (CY - q) / UY)} nudge={(d, up) => corner(false, box.b + (up || line ? 0 : d / 10), box.d + (up ? d / 10 : 0))} />
        <path className="frame" d={`M${L} ${T}H${L + W}`} />
        {long.map(([p, q]) => (
          <path key={p} className="mine thick" style={{ strokeLinecap: "butt" }} d={`M${place(p)} ${T}H${place(q)}`} />
        ))}
        {ends.map((p) => (
          <circle key={p} className="hole" cx={place(p)} cy={T} r="4" />
        ))}
        {short.map(([p, q]) => (
          <path key={p} className="mine" d={`M${place((p + q) / 2)} ${T - 28}V${T - 16}`} />
        ))}
        {edge && <circle className="pt" cx={place(0)} cy={T} r="5" />}
        <text x={L} y={T + 32}>−1</text>
        <text x={L + W / 2} y={T + 32}>0</text>
        <text x={L + W} y={T + 32}>1</text>
        <Grip svg={svg} x={place(t)} y={T} now={t} min={-1} max={1} says={`the time ${dec(t, 3)}`} kind="b" label="The time" move={(p) => time(((p - L) / W) * 2 * STEPS - STEPS)} nudge={(d) => time(u + d * 2)} />
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "8.6em" } as React.CSSProperties}>
        <p className="big">At the time {dec(t, 3)} the picture {now ? "grants the wish" : "does not grant the wish"}.</p>
        <p>
          {runs.length ? (long.length ? "The thick bars show the times that grant it, without the hollow ends. " : "") : edge ? "Of the times from −1 to 1 only the time 0 grants it. " : "At no time from −1 to 1 is this wish granted."}
          {short.length > 0 && `A stroke above the line stands for times too close together to draw, ${short.map(span).join(", and another one for times ")}. `}
          {edge ? `The dot at 0 has no neighbours ${before ? "after it" : after ? "before it" : "on either side"}: just ${before ? "after" : after ? "before" : "before and just after"} the time 0 the wish is not granted.` : runs.length ? "Around each time that grants it there are others." : ""}
        </p>
      </div>
    </>
  );
}
