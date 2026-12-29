"use client";

import { frame, type Vec } from "../contours";
import { Choose, Scrub, kept } from "../kit";
import { dec } from "../numbers";
import { meeting, roots } from "./lines-heights";
import "./maps.css";

const GIVEN = [
  { name: "the equation above", p: -7, c: 6 },
  { name: "shortly before they meet", p: -7, c: 7.1 },
  { name: "two that have met", p: -3, c: 2 },
  { name: "only one", p: 2, c: 3 },
];
const own = kept({ p: -7, c: 6 });
const { X, Y, P } = frame({ x: [-4.4, 4.4], y: [-16, 16] }, 700, 330, 10, 5);
const plus = (v: number, sign: string) => (v < 0 ? " − " : " + ") + dec(Math.abs(v), v % 1 ? 1 : 0) + sign;

/** The equation t³ + pt + c = 0 with two numbers that the reader pulls, its real roots, and how fast each of them moves with c. */
export default function RootsMove() {
  const { p, c } = own.use();
  const all = roots(p, c);
  const curve: Vec[] = Array.from({ length: 177 }, (_, i) => -4.4 + i * 0.05).map((t): Vec => [t, t ** 3 + p * t + c]).filter(([, h]) => Math.abs(h) < 19);
  const [still, moving] = [all.find((r) => r.speed === null), all.filter((r) => r.speed !== null)];
  // One scale for all bars, so that the longest still fits.
  const long = Math.min(160, 150 / Math.max(...moving.map((r) => Math.abs(r.speed!)), 1e-9));
  const met = !!still;
  const meet = p < 0 ? meeting(p) : 0;
  return (
    <>
      <p>
        Pull the two numbers in{" "}
        <span style={{ whiteSpace: "nowrap" }}>
          <i>t</i>³ + (<Scrub value={p} min={-9} max={3} label="The factor of t" on={(v) => own.set({ p: v })} />)<i>t</i> + (<Scrub value={c} min={-12} max={12} step={0.1} px={5} show={(v) => dec(v, 1)} label="The number c" on={(v) => own.set({ c: Math.round(v * 10) / 10 })} />) = 0
        </span>
        . Or take
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.p === p && g.c === c)} on={(i) => own.set({ p: GIVEN[i].p, c: GIVEN[i].c })} label="An equation" />
      <svg viewBox="0 0 720 340" className="art art--cut" role="img" aria-label={`The curve of t cubed${plus(p, "t")}${plus(c, "")} with its real roots`}>
        <path className="axis" d={`M${P([-4.4, 0])}L${P([4.4, 0])}`} />
        <path className="land land--high" d={`M${curve.map(P).join("L")}`} />
        {all.map(({ t, speed }, i) => (
          <g key={i}>
            {speed !== null && <path className="touch" style={{ strokeDasharray: "none", strokeWidth: 4 }} d={`M${P([t, 0])}h${(speed * long).toFixed(1)}`} />}
            <circle cx={X(t)} cy={Y(0)} r={8} className={speed === null ? "dot-b" : "dot-a"} />
          </g>
        ))}
      </svg>
      <div aria-live="polite" className="duo__say" style={{ "--say": "8.5em" } as React.CSSProperties}>
        <p className="big">{all.length === 1 ? "One real root" : met ? "Two different real roots" : "Three real roots"}: {all.map((r) => dec(r.t, 3)).join(", ")}.</p>
        <p>
          {moving.length > 0 && `If c grows, ${all.length === 1 ? "it moves" : moving.length < all.length ? `the root ${dec(moving[0].t, 3)} moves` : "they move"} with the ${moving.length === 1 ? "speed" : "speeds"} ${moving.map(({ speed }) => dec(speed!, Math.abs(speed!) < 0.095 ? 3 : 2)).join(", ")}. `}
          {still && `At ${dec(still.t, 3)} the curve is level, so the theorem says nothing about this root.`}
        </p>
        <p>
          {p === 0 && c === 0
            ? "All three have met in 0."
            : met
              ? c > 0
                ? "Two roots have met here. Make c a little larger, and both are gone."
                : "Two roots have met here. Make c a little smaller, and both are gone."
              : all.length === 3
                ? `The upper two meet at about c = ${dec(meet, 3)}, and the lower two at about c = ${dec(-meet, 3)}. The bars show the speeds, all on one scale.`
                : p < 0
                  ? `There are three real roots only for c between about ${dec(-meet, 3)} and ${dec(meet, 3)}.`
                  : "For this factor of t the curve goes strictly up, so there is one real root for every c."}
        </p>
      </div>
    </>
  );
}
