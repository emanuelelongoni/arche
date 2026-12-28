"use client";

import { useRef, useState } from "react";
import { Choose, Grip, Scrub, signed } from "../kit";
import { clamp } from "../numbers";
import { curve, distance, turns, type Point } from "../top-singular/turns";
import { running } from "./wires";
import "./two-wires.css";

const AT: Point[] = [[150, 200], [320, 200]];
const GIVEN: { name: string; line: Point[] }[] = [
  { name: "around one wire", line: [[70, 200], [95, 290], [190, 310], [240, 210], [205, 105], [110, 100]] },
  { name: "around both", line: [[60, 200], [140, 320], [330, 320], [415, 200], [330, 80], [140, 80]] },
  { name: "around none", line: [[235, 60], [205, 130], [215, 260], [235, 340], [262, 260], [270, 130]] },
];
const HOLD = 11;
const [W, H] = [300, 132];
const times = (n: number) => (!n ? "not at all" : `${Math.abs(n) === 1 ? "once" : Math.abs(n) === 2 ? "twice" : `${Math.abs(n)} times`}${n < 0 ? " backwards" : ""}`);

/** A pair of tongs that the reader bends around two wires with currents of the reader's choice, and the sum as it grows along the jaws. */
export default function TwoWires() {
  const svg = useRef<SVGSVGElement>(null);
  const [line, set] = useState(GIVEN[0].line);
  const [now, flow] = useState([3, -2]);
  const drawn = curve(line);
  const over = AT.findIndex((w) => distance(drawn, w) < HOLD);
  const around = AT.map((w) => turns(drawn, w));
  const total = around[0] * now[0] + around[1] * now[1];
  const sums = running(drawn, AT.map((at, i) => ({ at, current: now[i] })));
  const top = Math.max(1, ...sums.map(Math.abs)) * 1.1;
  const y = (v: number) => (H / 2 - (v / top) * (H / 2 - 8)).toFixed(1);
  const put = (i: number, a: number, b: number) => set(line.map((p, j) => (j === i ? [clamp(Math.round(a), 20, 450), clamp(Math.round(b), 20, 380)] : p)));
  const current = (i: number) => <Scrub value={now[i]} min={-5} max={5} label={`The current in the wire ${"pq"[i]}`} on={(v) => flow(now.map((n, j) => (j === i ? v : n)))} />;
  return (
    <>
      <p>
        Two wires, seen from above. In p the current is {current(0)}, in q it is {current(1)}. Pull the jaws by their six dots. Or begin with tongs
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.line.join() === line.join())} on={(i) => set(GIVEN[i].line)} label="Tongs to begin with" />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 470 400" className="art art--square wires" role="group" aria-label={`Closed tongs. They go around the wire p ${times(around[0])}, and around q ${times(around[1])}.`}>
          <path className="jaws" d={`M${drawn.map((p) => p.join(" ")).join("L")}Z`} />
          <circle className="from" cx={drawn[0][0]} cy={drawn[0][1]} r={15} />
          {AT.map(([x, w], i) => (
            <g key={i}>
              <circle className="wire" cx={x} cy={w} r={HOLD} data-hit={over === i || undefined} />
              <text className="sym" x={x} y={w - 20}>
                {"pq"[i]}
              </text>
            </g>
          ))}
          {line.map(([x, w], i) => (
            <Grip key={i} svg={svg} x={x} y={w} now={i + 1} min={1} max={6} says={`${x} to the right, ${400 - w} up`} kind="a" label={`Dot ${i + 1} of the jaws`} move={(a, b) => put(i, a, b)} nudge={(d, upright) => (upright ? put(i, x, w - 8 * d) : put(i, x + 8 * d, w))} />
          ))}
        </svg>
        <div>
          <svg viewBox={`0 0 ${W} ${H}`} className="art growing" role="img" aria-label="The sum as it grows on the way around, from the ringed dot back to it.">
            <path className="zero" d={`M0 ${y(0)}H${W}`} />
            {over < 0 && (
              <>
                <path className="sum" d={`M${sums.map((v, i) => `${((i / (sums.length - 1)) * (W - 12)).toFixed(1)} ${y(v)}`).join("L")}`} />
                <circle className="end" cx={W - 12} cy={y(total)} r={5} />
              </>
            )}
          </svg>
          <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as React.CSSProperties}>
            {over >= 0 ? (
              <>
                <p className="big">The jaws touch the wire {"pq"[over]}.</p>
                <p>There the field has no value, and the sum has no meaning. On the other side it will differ by {Math.abs(now[over])}.</p>
              </>
            ) : (
              <>
                <p className="big">The display shows {signed(total)}.</p>
                <p>
                  Against the clock, the jaws go around p {times(around[0])} and around q {times(around[1])}. {total ? "The curve above shows how the sum grows from the ringed dot. Its shape depends on how you bend the jaws, its end does not." : around.some((n) => n) && now.some((n) => n) ? "The currents that go through cancel in the sum, or are zero." : "The sum rises and falls on the way, and in the end nothing is left."}
                </p>
              </>
            )}
          </div>
        </div>
      </div>
    </>
  );
}
