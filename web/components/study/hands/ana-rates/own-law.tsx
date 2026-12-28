"use client";

import { useRef, type ReactNode } from "react";
import { Choose, Grip, kept } from "../kit";
import { clamp, dec } from "../numbers";
import { fate, place, rate, rests, type Law } from "./lines";
import "./rates.css";

const GIVEN: { name: string; law: Law; a: number }[] = [
  { name: "room for only so many", law: [0, 1, 1.5, 0, -1.5], a: 0.3 },
  { name: "a rest that repels", law: [-1.5, -1, 0, 1, 1.5], a: 2.2 },
  { name: "no rest at all", law: [1, 0.5, 1.5, 0.5, 1], a: 0.5 },
  { name: "a whole piece of rest", law: [1.5, 0, 0, 0, -1.5], a: 0.4 },
];
/** At most two decimals, and none that are 0. */
const short = (v: number) => dec(v, 2).replace(/\.?0+$/, "");
/** A place of rest as a whole number and a fraction. The rates are halves up to 2, so the denominator is at most 8. */
function parts(at: number) {
  const i = Math.floor(at + 1e-9);
  for (let d = 1; d <= 8; d++) if (Math.abs((at - i) * d - Math.round((at - i) * d)) < 1e-9) return [i, Math.round((at - i) * d), d];
  return [i, 0, 1];
}
/** The beginning in words: every twentieth has two decimals, and a place of rest may need a fraction. */
function told(a: number) {
  const [i, n, d] = parts(a);
  return Math.abs(a * 100 - Math.round(a * 100)) < 1e-9 ? dec(a) : `${i ? `${i} and ` : ""}${n}/${d}`;
}
/** A place of rest exactly. */
function Exact({ at }: { at: number }) {
  const [i, n, d] = parts(at);
  if (!n) return <>{i}</>;
  return (
    <>
      {i > 0 && i}
      <span className="fr">
        <sup>{n}</sup>⁄<sub>{d}</sub>
      </span>
    </>
  );
}
const own = kept({ law: GIVEN[0].law, a: GIVEN[0].a });
const [L, U, ZERO] = [40, 95, 150];
const X = (x: number) => L + x * U;
const TRACK = 312;
const F = (f: number) => ZERO - f * 60;
/** The second drawing: the time to the right, the place upwards. */
const LONG = 6;
const T = (t: number) => 40 + (t / LONG) * 380;
const Z = (x: number) => 290 - x * 65;

/** The reader draws a law and chooses where to begin, and the page says where that motion goes. */
export default function OwnLaw() {
  const { law, a } = own.use();
  const svg = useRef<SVGSVGElement>(null);
  const still = rests(law);
  /** Every tenth, and the places of rest exactly. */
  const setA = (v: number, snap = 0.06) => {
    const at = clamp(v, 0, 4);
    const r = still.find((s) => Math.abs(s - at) < snap);
    own.set({ a: r ?? Math.round(at * 20) / 20 });
  };
  const lift = (i: number, f: number) => own.set({ law: law.map((v, k) => (k === i ? clamp(Math.round(f * 2) / 2, -2, 2) : v)) });
  const goes = fate(law, a);
  const f = rate(law, a);
  const path = Array.from({ length: 241 }, (_, i) => (i * LONG) / 240).map((t) => [t, place(law, a, t)]);
  const inside = path.filter(([, x]) => x >= -0.25 && x <= 4.25);
  let says: [ReactNode, ReactNode];
  if (goes.kind === "stays") says = ["It stays where it is.", "The rate there is 0. By this law it has always been there, and will always be."];
  else if (goes.kind === "leaves")
    says = [
      `It runs ${goes.up ? "up" : "down"} beyond every bound.`,
      `No place of rest lies on its way. Outside of the drawing the rate keeps its last value, ${short(law[goes.up ? 4 : 0])}. So your rate stays bounded, and there is no last day.`,
    ];
  else {
    const c = goes.place;
    const beyond = rate(law, c + (c > a ? 1e-6 : -1e-6));
    const edge = c > a ? Math.ceil(c - 1e-9) - 1 : Math.floor(c + 1e-9) + 1;
    const slope = Math.abs(rate(law, edge) / (edge - c));
    const other = Math.abs(beyond) < 1e-9 ? "Beyond this place your law is 0 on a whole piece." : beyond * f < 0 ? "From the other side one comes to it as well." : "On the other side the arrow leads away from it.";
    says = [
      <>
        It approaches <Exact at={c} /> and never arrives.
      </>,
      <>
        Near <Exact at={c} />, on this side, the distance is halved again and again, each time in about {dec(Math.LN2 / slope)} units of time. {other}
      </>,
    ];
  }
  return (
    <>
      <p>Draw your own rule: pull the five points of the curve of <i>f</i> up and down. Then choose on the line where to begin. Or start with</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.law.every((v, i) => v === law[i]))} on={(i) => own.set({ law: GIVEN[i].law, a: GIVEN[i].a })} label="A law to begin with" />
      <div className="duo duo--even">
        <svg ref={svg} viewBox="0 0 460 350" className="art art--square" role="group" aria-label={`The curve of f with the values ${law.map((v) => dec(v, 1)).join(", ")} at 0, 1, 2, 3, 4, and arrows on the line of states`}>
          <text x={L - 22} y={24} className="sym">
            f
          </text>
          <path className="axis" d={`M${X(0) - 20} ${ZERO}H${X(4) + 20}`} />
          {[0.5, 1.5, 2.5, 3.5].map((x) => {
            const r = rate(law, x);
            const long = 14 * Math.sign(r);
            return Math.abs(r) < 0.05 || still.some((s) => Math.abs(s - x) < 0.2) ? null : <path key={x} className="hop hop-b" d={`M${X(x) - long} ${ZERO}h${2 * long}m${-long / 2} -7l${long / 2} 7l${-long / 2} 7`} />;
          })}
          <path className="law" d={`M${law.map((v, i) => `${X(i)} ${F(v)}`).join("L")}`} />
          {law.map((v, i) => i < 4 && v === 0 && law[i + 1] === 0 && <path key={i} className="gap" d={`M${X(i)} ${ZERO}H${X(i + 1)}`} />)}
          {still.map((s) => (
            <circle key={s} cx={X(s).toFixed(1)} cy={ZERO} r={6} className="weight" />
          ))}
          {[0, 1, 2, 3, 4].map((i) => (
            <text key={i} x={X(i)} y={345}>
              {i}
            </text>
          ))}
          <path className="guide" d={`M${X(0)} ${TRACK}H${X(4)}M${X(a)} ${ZERO}V${TRACK}`} />
          <circle cx={X(a)} cy={ZERO} r={6} className="dot-b" />
          <Grip svg={svg} x={X(a)} y={TRACK} now={a} min={0} max={4} says={told(a)} kind="b" label="Where the motion begins" move={(x) => setA((x - L) / U)} nudge={(d) => setA(a + d / 10, 0.049)} />
          {law.map((v, i) => (
            <Grip key={i} svg={svg} x={X(i)} y={F(v)} now={v} min={-2} max={2} kind="a" label={`The rate at ${i}`} move={(_, y) => lift(i, (ZERO - y) / 60)} nudge={(d) => lift(i, v + d / 2)} />
          ))}
        </svg>
        <svg viewBox="0 0 460 350" className="art art--square" role="img" aria-label="The place as time goes on">
          <path className="axis" d={`M${T(0)} 14V${Z(-0.25)}H440`} />
          {still.map((s) => (
            <path key={s} className="guide" d={`M${T(0)} ${Z(s).toFixed(1)}H440`} />
          ))}
          {inside.length > 1 && <path className="beside" style={{ strokeWidth: 3 }} d={`M${inside.map(([t, x]) => `${T(t).toFixed(1)} ${Z(x).toFixed(1)}`).join("L")}`} />}
          {[0, 1, 2, 3, 4].map((i) => (
            <text key={i} x={22} y={Z(i) + 6}>
              {i}
            </text>
          ))}
          <circle cx={T(0)} cy={Z(a).toFixed(1)} r={6} className="dot-b" />
          <text x={410} y={Z(-0.25) + 26}>
            time
          </text>
        </svg>
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7em" } as React.CSSProperties}>
        <p className="big">{says[0]}</p>
        <p>{says[1]}</p>
      </div>
    </>
  );
}
