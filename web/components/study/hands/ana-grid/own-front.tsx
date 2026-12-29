"use client";

import { useRef, useState } from "react";
import { Choose, Grip, Scrub, signed } from "../kit";
import { clamp, dec } from "../numbers";
import { fixed, front, looks, parabola, spreadWeights } from "./fronts";

const SIDE = 62;
const SEEN = 26;
const WAYS = ["From a line", "From a parabola", "Looks first"];
/** A weight, without zeros at its end. */
const weight = (v: number) => signed(Number(v.toFixed(3)) || 0);
const Y = (v: number) => Math.round((190 - 120 * clamp(v, -0.4, 1.45)) * 10) / 10;

/** The reader's own front: the river, the steps, and the spread of the weights. With `look` also the rule that looks first. */
export default function OwnFront({ look = "" }: { look?: string }) {
  const more = look !== "";
  const [r, setR] = useState(0.5);
  const [n, setN] = useState(more ? 40 : 12);
  const [part, setPart] = useState(0); // the share of the spread that the line has
  const [way, setWay] = useState(1);
  const svg = useRef<SVGSVGElement>(null);
  const spread = Math.round(part * r * (1 - r) * 1e4) / 1e4;
  const w = more ? (way === 1 ? parabola(r) : spreadWeights(r, r * (1 - r))) : spreadWeights(r, spread);
  const v = front(more && way === 2 ? (x) => looks(x, r) : (x) => fixed(x, w), n, SIDE);
  const first = Math.round(n * r) - SEEN / 2;
  const X = (j: number) => Math.round((20 + ((j - first) * 520) / SEEN) * 10) / 10;
  const seen = Array.from({ length: SEEN + 1 }, (_, i) => first + i);
  const high = Math.max(...v);
  const wide = v.filter((x) => x > 0.1 && x < 0.9).length;
  const edge = n * r;
  const orderly = high <= 1 + 1e-9 && v.every((x, i) => i === 0 || x <= v[i - 1] + 1e-9);
  const S = (p: number) => Math.round((60 + p * 440) * 10) / 10;
  const put = (p: number) => setPart(Math.round(clamp(p, 0, 1) * 20) / 20);
  return (
    <>
      {more && <Choose names={WAYS} at={way} on={setWay} label="The rule" />}
      <p>
        The river moves the front by <Scrub value={r} min={0.1} max={0.9} step={0.1} px={18} show={(x) => dec(x, 1)} label="Columns in each step" on={(x) => setR(Math.round(x * 10) / 10)} /> columns in each step. This is the table after <Scrub value={n} min={1} max={40} px={8} label="Number of steps" on={setN} /> {n === 1 ? "step" : "steps"}.
      </p>
      <div className="duo">
        <svg ref={svg} viewBox={`0 0 560 ${more ? 215 : 290}`} className="art" role="group" aria-label="The calculated front, and the true one">
          <path className="axis" d="M8 190H552" />
          <path className="guide" d={`M8 ${Y(1)}H552`} />
          <path className="goal" d={`M8 ${Y(1)}H${X(edge)}V${Y(0)}H552`} />
          <path className="hop hop-b" d={`M${seen.map((j) => `${X(j)} ${Y(v[j + SIDE])}`).join("L")}`} style={{ strokeWidth: 2.4 }} />
          {seen.map((j) => (
            <circle key={j} cx={X(j)} cy={Y(v[j + SIDE])} r={4} style={{ fill: v[j + SIDE] > 1 + 1e-9 ? "var(--accent)" : "var(--other)" }} />
          ))}
          {!more && (
            <>
              <path className="axis" d={`M${S(0)} 245H${S(1)}M${S(0)} 238V252M${S(1)} 238V252`} />
              <text x={S(0)} y={276} textAnchor="middle">parabola</text>
              <text x={S(1)} y={276} textAnchor="middle">line</text>
              <Grip svg={svg} x={S(part)} y={245} now={spread} min={0} max={Math.round(r * (1 - r) * 1e4) / 1e4} kind="a" label="Spread of the weights" move={(px) => put((px - 60) / 440)} nudge={(d) => put(part + d / 20)} />
            </>
          )}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">{orderly ? "The front only falls." : `Up to ${dec(high, 2)}, where at most 1 is possible.`}</p>
          <p>{wide === 0 ? "No value lies" : wide === 1 ? "One value lies" : `${wide} values lie`} between 0.1 and 0.9.</p>
          <p>
            {more && way === 2
              ? "The weights are chosen anew at each place and in each step."
              : `The weights are ${weight(w[0])} for the left neighbour, ${weight(w[1])} for the place itself and ${weight(w[2])} for the right neighbour.`}
          </p>
          {!more && <p>The spread is {weight(spread)} in each step.</p>}
        </div>
      </div>
    </>
  );
}
