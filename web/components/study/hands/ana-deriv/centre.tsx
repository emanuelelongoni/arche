"use client";

import { useRef, useState } from "react";
import { Choose, Grip, Scrub } from "../kit";
import { clamp, dec } from "../numbers";
import { SMOOTH, error, guess, turns } from "./wander";
import "./deriv.css";

const X = (x: number) => 230 + x * 70;
const XS = Array.from({ length: 321 }, (_, j) => -3.2 + j / 50);
const WAY = Array.from({ length: 401 }, (_, j) => j / 400);
const list = (v: string[]) => (v.length < 2 ? v.join("") : `${v.slice(0, -1).join(", ")} and ${v.at(-1)}`);

/** The reader keeps a place x and lets the centre walk to it. Beside the curve stands the error at each moment of the walk. */
export default function Centre() {
  const [i, setI] = useState(0);
  const [n, setN] = useState(2);
  const [x, setX] = useState(2.6);
  // The way in twentieths, so that a new place keeps the centre on the way.
  const [way, setWay] = useState(6);
  const svg = useRef<SVGSVGElement>(null);
  const s = SMOOTH[i];
  const t = (way / 20) * x;
  const height = s.d(0, x);
  const g = guess(s, n, t, x);
  const e = error(s, n, t, x);
  const at = turns(s, n, x);
  const errors = WAY.map((r) => error(s, n, r * x, x));
  const start = errors[0];
  const worst = Math.max(...errors.map(Math.abs));
  const none = at === "never" || x === 0;
  const Y = (y: number) => 400 - ((clamp(y, s.low - 40, s.high + 40) - s.low) / (s.high - s.low)) * 370;
  const [lo, hi] = none ? [-1, 1] : [Math.min(0, ...errors), Math.max(0, ...errors)];
  const U = (r: number) => 40 + r * 380;
  const V = (v: number) => 380 - ((v - lo) / (hi - lo)) * 330;
  const line = (f: (v: number) => number) => `M${XS.map((v) => `${X(v).toFixed(1)} ${Y(f(v)).toFixed(1)}`).join("L")}`;
  const walk = (px: number) => x !== 0 && setWay(clamp(Math.round(((px - 230) / 70 / x) * 20), 0, 20));
  const places = at === "never" ? [] : at.map((v) => dec(v, 2));
  return (
    <>
      <p>
        Pull your place <i>x</i>, and then let the centre <i>t</i> walk from 0 to it. The polynomial has the degree{" "}
        <Scrub value={n} min={0} max={4} px={24} label="The degree of the polynomial" on={setN} />.
      </p>
      <Choose names={SMOOTH.map((q) => q.name)} at={i} on={setI} label="The function" />
      <div className="duo duo--even">
        <svg ref={svg} viewBox="0 0 460 460" className="art art--square" role="group" aria-label="The curve, the polynomial with its centre on the curve, and the error over your place">
          <clipPath id="centre-view"><rect x={4} y={20} width={452} height={390} /></clipPath>
          <path className="axis" d="M6 420H454" />
          <g clipPath="url(#centre-view)">
            <path className="hop hop-a thin" d={line((v) => s.d(0, v))} />
            <path className="hop hop-b thin" d={line((v) => guess(s, n, t, v))} />
            <path className="guide" d={`M${X(x)} 420V${Y(height).toFixed(1)}`} />
            <path className="error-bar" d={`M${X(x)} ${Y(height).toFixed(1)}V${Y(g).toFixed(1)}`} />
          </g>
          <text x={X(0)} y={450} textAnchor="middle">0</text>
          <Grip svg={svg} x={X(x)} y={420} now={x} min={-3} max={3} kind="a" label="Your place x" move={(px) => setX(clamp(Math.round((px - 230) / 7) / 10, -3, 3))} nudge={(d) => setX(clamp(Math.round(x * 10 + d) / 10, -3, 3))} />
          <Grip svg={svg} x={X(t)} y={Number(Y(s.d(0, t)).toFixed(1))} now={Number(t.toFixed(2))} min={Math.min(0, x)} max={Math.max(0, x)} kind="b" label="The centre t" move={walk} nudge={(d) => setWay(clamp(way + (x < 0 ? -d : d), 0, 20))} />
        </svg>
        <svg viewBox="0 0 460 460" className="art art--square" role="img" aria-label="The error while the centre walks">
          <path className="axis" d={`M${U(0)} ${V(0)}H${U(1)}`} />
          <path className="hop hop-a thin" d={none ? `M${U(0)} ${V(0)}H${U(1)}` : `M${WAY.map((r, j) => `${U(r).toFixed(1)} ${V(errors[j]).toFixed(1)}`).join("L")}`} />
          {!none && at.map((v) => <circle key={v} className="found" cx={Number(U(v / x).toFixed(1))} cy={Number(V(error(s, n, v, x)).toFixed(1))} r={7} />)}
          <path className="error-bar" d={`M${U(way / 20)} ${V(0).toFixed(1)}V${V(none ? 0 : e).toFixed(1)}`} />
          <circle className="dot-b" cx={U(way / 20)} cy={Number(V(none ? 0 : e).toFixed(1))} r={7} />
          <text x={U(0)} y={446} textAnchor="middle">0</text>
          <text x={U(1)} y={446} textAnchor="middle">x</text>
        </svg>
      </div>
      <p className="cap">First the curve and the polynomial with the centre <i>t</i>. The thick piece is its error at <i>x</i>. Then the same error during the whole walk, from 0 to <i>x</i>, on a scale of its own.</p>
      <div className="duo__say" aria-live="polite" style={{ "--say": "12.5em" } as React.CSSProperties}>
        <p>
          With the centre at {dec(t, 2)} the polynomial gives {dec(g, 3)} at {dec(x, 1)}. The true height is {dec(height, 3)}, so the error is {dec(e, 3)}.
        </p>
        <p className="big">
          {x === 0
            ? "Your place is the start itself, and there is nothing to guess."
            : at === "never"
              ? "The error is 0 on the whole way. This function is its own polynomial."
              : at.length === 0
                ? "On the whole way the next derivative keeps its sign. So the size of the error never grows."
                : `At ${list(places)} the next derivative changes its sign, and there the error turns round.`}
        </p>
        {!none && (
          <p>
            At the start the error is {dec(start, 3)}, and at the end it is 0.{at.length > 0 && worst > Math.abs(start) * 1.001 + 1e-9 && <> On the way its size goes up to {dec(worst, 3)}. So a nearer centre can guess worse.</>}
          </p>
        )}
      </div>
    </>
  );
}
