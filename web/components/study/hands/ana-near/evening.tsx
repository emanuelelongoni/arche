"use client";

import { useRef } from "react";
import { Choose, Grip, Scrub, kept } from "../kit";
import { about, clamp, gcd, some } from "../numbers";
import { area, evening, lastArea, lastGap, light, peak, type Ramp } from "./ramps";
import "./near.css";

const GIVEN: { name: string; r: Ramp }[] = [
  { name: "a slow hand", r: { s: -10, t: 14 } },
  { name: "a quick hand", r: { s: 0, t: 1 } },
  { name: "bright at eight", r: { s: -4, t: 0 } },
  { name: "a switch", r: { s: 0, t: 0 } },
];
/** The evening that the reader proposes as the last one, and the evening it is compared with. */
const own = kept<Ramp & { n: number }>({ ...GIVEN[0].r, n: 4 });
const [W, L, R, LOW, HIGH] = [640, 34, 606, 262, 46];
const X = (m: number) => L + ((m + 30) / 60) * (R - L);
const Y = (v: number) => LOW - v * (LOW - HIGH);
const line = ({ s, t }: Ramp) => `M${X(-30)} ${Y(0)}H${X(s)}${s === t ? "M" : "L"}${X(t)} ${Y(1)}H${X(30)}`;
const when = (m: number) => (m === 0 ? "at eight" : `${Math.abs(m)} ${Math.abs(m) === 1 ? "minute" : "minutes"} ${m < 0 ? "before" : "after"} eight`);

/** A curve for the last evening, proposed by the reader, measured with the area between the curves or with the largest gap. */
export default function Evening({ show = "area" }: { show?: "area" | "gap" }) {
  const { s, t, n } = own.use();
  const svg = useRef<SVGSVGElement>(null);
  const r = { s, t };
  const e = evening(n);
  const jump = s === t;
  const back = (x: number) => clamp(Math.round(((x - L) / (R - L)) * 60 - 30), -28, 28);
  const from = (m: number) => own.set({ s: clamp(m, -28, 28), t: Math.max(t, clamp(m, -28, 28)) });
  const to = (m: number) => own.set({ t: clamp(m, -28, 28), s: Math.min(s, clamp(m, -28, 28)) });
  const rest = show === "area" ? lastArea(r) : lastGap(r);
  const worst = peak(r, e);
  const now = show === "area" ? area(r, e) : worst.v;
  // Not reached is only the gap just before a switch at t > 0 with t (n+1) <= 60. There the evening has the height t (n+1)/60.
  const k = gcd(t * (n + 1), 60);
  const sup = now === 1 ? "1" : `${(t * (n + 1)) / k}/${60 / k}, ${about(now, 3)}`;
  // The area between the curves, as strips.
  const strips = Array.from({ length: 480 }, (_, i) => -30 + (i + 0.5) / 8).map((m) => [m, light(r, m), light(e, m)]);
  return (
    <>
      <p>
        {show === "area" ? "Propose a last evening yourself: pull the moment when the light begins, and the moment when it is full." : "This is the evening that you proposed. Now the largest gap counts, or the least upper bound of the gaps if none is the largest."} Compare it with evening{" "}
        <Scrub value={n} min={1} max={99} px={6} label="Number of the evening" on={(k) => own.set({ n: k })} />.
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.r.s === s && g.r.t === t)} on={(i) => own.set(GIVEN[i].r)} label="An evening to begin with" />
      <div className="duo">
        <svg ref={svg} viewBox={`0 0 ${W} 310`} className="art" role="group" aria-label={`Your evening: the light begins ${when(s)} and is full ${when(t)}`}>
          {show === "area" ? <path className="between" d={strips.map(([m, p, q]) => `M${X(m).toFixed(1)} ${Y(p).toFixed(1)}V${Y(q).toFixed(1)}`).join("")} /> : <path className={worst.reached ? "widest" : "widest open"} d={`M${X(worst.at)} ${Y(worst.heights[0])}V${Y(worst.heights[1])}`} />}
          <path className="axis" d={`M${L} ${LOW + 14}H${R}M${X(0)} ${LOW + 9}v10`} />
          <text x={X(0)} y={LOW + 42}>
            eight
          </text>
          <path className="hop hop-b" d={line(e)} />
          {jump && <path className="jump" d={`M${X(s)} ${Y(0)}V${Y(1)}`} />}
          <path className="hop hop-a yours" d={line(r)} />
          <Grip svg={svg} x={X(s)} y={Y(0)} now={s} min={-28} max={28} says={when(s)} kind="a" label="The light begins" move={(x) => from(back(x))} nudge={(d) => from(s + d)} />
          <Grip svg={svg} x={X(t)} y={Y(1)} now={t} min={-28} max={28} says={when(t)} kind="a" label="The light is full" move={(x) => to(back(x))} nudge={(d) => to(t + d)} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          {jump && <p>At the moment of the jump your light is already full: the upper dot counts.</p>}
          <p>
            {show === "area"
              ? `The area between yours and evening ${n} is ${some(now)} of an hour.`
              : worst.reached
                ? `The largest gap between yours and evening ${n} is ${some(now)}.`
                : `Just before yours jumps, the gap to evening ${n} goes to ${sup}. It never reaches this number.`}
          </p>
          {show === "area" ? (
            rest === 0 ? (
              <>
                <p className="big">Later evenings come as close to yours as you like.</p>
                <p>But yours jumps at eight. This is a switch, and no dimmer can draw it.</p>
              </>
            ) : (
              <>
                <p className="big">Yours is not the last evening.</p>
                <p>
                  The areas to later and later evenings tend to {some(rest)}, not to 0. {s < 0 ? "Yours is already on for a while before eight." : `Yours is not bright ${jump ? `until ${when(t)}` : "at once after eight"}.`}
                  {jump && " And it jumps."}
                </p>
              </>
            )
          ) : (
            <>
              <p className="big">The largest gaps to later and later evenings tend to {rest === 1 ? "1" : about(rest, 2)}.</p>
              <p>
                {jump
                  ? s === 0
                    ? "At eight the switch is bright already, and each evening is still dark. So the largest gap is 1, each time."
                    : `Yours jumps from 0 to 1 ${when(s)}. ${s < 0 ? "At this moment every evening is still dark." : "Just before, the late evenings are bright already."} So the largest gap to them is 1.`
                  : `At eight yours has the height ${about(light(r, 0), 2)}. A late evening is dark there and bright a moment later, so it is far from yours before or after. Whatever evening you propose, this limit is at least ½.`}
              </p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
