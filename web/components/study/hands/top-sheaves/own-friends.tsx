"use client";

import { useRef, useState } from "react";
import { Choose, Grip, signed } from "../kit";
import { clamp } from "../numbers";
import { FIELDS, SECTORS, differences, written } from "./lamp";
import "./sheaves.css";

const [W, FROM, TO, TURN] = [640, -75, 315, 52];
const X = (t: number) => ((t - FROM) / (TO - FROM)) * W;
const Y = (deg: number) => Math.round((212 - (deg / 360) * TURN) * 100) / 100;
const WHO = ["first", "second", "third"];
const times = (n: number) => (n === 1 ? "once" : n === 2 ? "twice" : `${n} times`);

/** Another direction for the three friends at the lamp. The reader adds whole turns, and one number does not change. */
export default function OwnFriends() {
  const svg = useRef<SVGSVGElement>(null);
  const [which, pick] = useState(0);
  const [n, add] = useState([0, 0, 0]);
  const c = differences(which, n);
  const { turns } = FIELDS[which];
  const line = (k: number, by = 0) => {
    const [a, b] = SECTORS[k];
    return `M${Array.from({ length: 51 }, (_, i) => a + ((b - a) * i) / 50)
      .filter((t) => t + by >= FROM && t + by <= TO)
      .map((t) => `${X(t + by).toFixed(1)} ${Y(written(which, n, k, t)).toFixed(1)}`)
      .join("L")}`;
  };
  const put = (k: number, v: number) => add(n.map((m, i) => (i === k ? clamp(Math.round(v), -2, 2) : m)));
  return (
    <>
      <p>The direction that the friends write down:</p>
      <Choose names={FIELDS.map((f) => f.name)} at={which} on={pick} label="The direction" />
      <p>Pull the lines of the friends. They move by whole turns.</p>
      <svg ref={svg} viewBox={`0 0 ${W} 400`} className="art art--square way-round" role="group" aria-label="The numbers of the three friends on the way around the lamp, laid out flat">
        {[-60, 300].map((t) => (
          <path key={t} className="strip__edge" d={`M${X(t)} 0V360`} />
        ))}
        {[-3, -2, -1, 0, 1, 2, 3].map((v) => (
          <path key={v} className="turn-line" d={`M0 ${Y(360 * v)}H${W}`} />
        ))}
        {SECTORS.map((_, k) => (
          <path key={k} className={`hand hand--${k}`} d={line(k)} />
        ))}
        <path className="hand hand--0" opacity={0.45} d={line(0, 360)} />
        {SECTORS.map(([a, b], k) => {
          const m = (a + b) / 2;
          return <Grip key={k} svg={svg} x={X(m)} y={Y(written(which, n, k, m))} now={n[k]} min={-2} max={2} says={`${signed(n[k])} turns added`} kind="a" label={`The numbers of the ${WHO[k]} friend`} move={(_, y) => put(k, (212 - y) / TURN - FIELDS[which].lift(m) / 360)} nudge={(d) => put(k, n[k] + d)} />;
        })}
        {[0, 90, 180, 270].map((t) => (
          <text key={t} x={X(t)} y={390}>
            {["east", "north", "west", "south"][t / 90]}
          </text>
        ))}
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "8.5em" } as React.CSSProperties}>
        <p className="big">
          {c.every((v) => v === 0) ? "All three agree." : `Where two have written, they differ by ${signed(c[0])}, ${signed(c[1])} and ${signed(c[2])} turns.`}
        </p>
        <p>
          c<sub>01</sub> + c<sub>12</sub> − c<sub>02</sub> = {signed(-turns)}, whatever turns you add.{" "}
          {turns ? `This direction turns ${times(Math.abs(turns))} ${turns > 0 ? "against" : "with"} the clock while one walks once around the lamp against the clock.` : "This direction turns forward and then back again."}
        </p>
        <p>{turns ? "So the three can never all agree." : c.every((v) => v === 0) ? "Together their numbers are one angle for the whole square." : "So nothing prevents them from agreeing. Make them agree."}</p>
      </div>
    </>
  );
}
