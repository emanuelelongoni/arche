"use client";

import { useRef } from "react";
import { Choose, Grip, Scrub, kept } from "../kit";
import { clamp, dec } from "../numbers";
import { clock } from "./race";
import { arrival, corners, place, posts, whole, type Told } from "./stories";
import "./cont.css";

const at = (...i: number[]) => posts.map((_, k) => (i.includes(k) ? 1 : 0));
const GIVEN = [
  { name: "a rest in the middle", on: at(4) },
  { name: "no rest", on: at() },
  { name: "three rests", on: at(1, 4, 6) },
  { name: "a rest at the finish", on: at(8) },
];
/** Which lamp posts she rests at, how long she rests at each, and the moment that is looked at. */
const own = kept<{ on: number[]; secs: number; t: number }>({ on: GIVEN[0].on, secs: 60, t: 290 });
const [S, O, B] = [330, 60, 372];

/** One run, told by the clock and told by the way. The reader puts the rests, and moves one moment. */
export default function TwoStories() {
  const { on, secs, t } = own.use();
  const svg = useRef<SVGSVGElement>(null);
  const o: Told = { pace: 270, rests: on.map((v) => v * secs) };
  const end = whole(o);
  const now = Math.min(t, end);
  const x = place(o, now);
  const back = arrival(o, x);
  const U = (v: number) => (v / end) * S;
  const V = (km: number) => (km / 2) * S;
  const c = corners(o);
  const set = (v: number) => own.set({ t: clamp(Math.round(v / 5) * 5, 0, end) });
  const right = 540;
  /** The second story is the first one, reflected: over each place the time of arrival. */
  const runs: [number, number][][] = [];
  c.forEach(([a, p], i) => {
    if (!i || c[i - 1][1] === p) runs.push([[a, p]]);
    else runs.at(-1)!.push([a, p]);
  });
  /** At a rest the time of arrival jumps: it has the value at which she comes, and just behind it the one at which she goes on. */
  const leaps = o.rests.slice(0, 8).flatMap((r, i) => (r > 0 ? [{ p: posts[i], come: arrival(o, posts[i]), go: arrival(o, posts[i]) + r }] : []));
  const mark = Math.min(6, U(secs) / 2);
  const rounded = Math.abs(x * 100 - Math.round(x * 100)) > 1e-7;
  const lines = runs.filter((l) => l.length > 1);
  return (
    <>
      <p>
        Touch a lamp post on the left, and she rests there for <Scrub value={secs} min={30} max={120} step={30} px={24} label="Length of a rest, in seconds" on={(s) => own.set({ secs: s })} /> seconds. Then pull the moment along the clock.
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.on.join() === on.join())} on={(i) => own.set({ on: GIVEN[i].on })} label="A run to begin with" />
      <svg ref={svg} viewBox="0 0 900 440" className="art" role="group" aria-label="Left, the place at each time. Right, the time of arrival at each place">
        <path className="axis" d={`M${O} ${B - S}V${B}H${O + S}M${right} ${B - S}V${B}H${right + S}`} />
        <text x={O} y={B - S - 16} data-start="" className="cap">
          the place at each time
        </text>
        <text x={right} y={B - S - 16} data-start="" className="cap">
          the arrival at each place
        </text>
        {posts.map((p, i) => (
          <g key={i} className="post-key" role="button" tabIndex={0} aria-pressed={!!on[i]} aria-label={`Rest at ${dec(p, 2)} kilometres`} onClick={() => own.set({ on: on.map((v, k) => (k === i ? 1 - v : v)) })} onKeyDown={(e) => (e.key === "Enter" || e.key === " ") && (e.preventDefault(), own.set({ on: on.map((v, k) => (k === i ? 1 - v : v)) }))}>
            <rect className="hit" x={O - 44} y={B - V(p) - 20} width={52} height={40} />
            <circle className={on[i] ? "found" : "unlit"} cx={O - 18} cy={B - V(p)} r={9} />
          </g>
        ))}
        <path className="hop hop-a tale" d={`M${c.map(([a, p]) => `${O + U(a)} ${B - V(p)}`).join("L")}`} />
        {lines.map((l, i) => (
          <path key={i} className="hop hop-a tale" d={`M${l.map(([a, p]) => `${right + V(p)} ${B - U(a)}`).join("L")}`} />
        ))}
        <path className="guide" d={`M${O + U(now)} ${B}V${B - V(x)}H${O}M${right + V(x)} ${B}V${B - U(back)}H${right}`} />
        <circle className="dot-b" cx={O + U(now)} cy={B - V(x)} r={7} />
        <circle className="dot-b" cx={right + V(x)} cy={B - U(back)} r={7} />
        {/* The marks at the jumps come last, so that nothing covers them. */}
        {leaps.map((j) => (
          <g key={j.p}>
            <circle className="missing" cx={right + V(j.p)} cy={B - U(j.go)} r={mark * 0.85} style={{ strokeWidth: mark * 0.3 }} />
            <circle className="taken" cx={right + V(j.p)} cy={B - U(j.come)} r={mark} />
          </g>
        ))}
        <text x={right + V(x)} y={B + 28}>
          {rounded && "≈ "}
          {dec(x, 2)}
        </text>
        <Grip svg={svg} x={O + U(now)} y={B + 22} now={now} min={0} max={end} says={`${clock(now)} minutes`} kind="b" label="The moment" move={(px) => set(((px - O) / S) * end)} nudge={(d) => set(now + d * 5)} />
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6.6em" } as React.CSSProperties}>
        <p>
          <i>t</i> = {clock(now)}. At this moment she is at <i>s</i>(<i>t</i>) {rounded ? "≈" : "="} {dec(x, 2)}, and she arrived there at <i>T</i>(<i>s</i>(<i>t</i>)) = {clock(back)}
          {Math.abs(back - now) < 1e-6 ? <>. This is <i>t</i> again.</> : <>. This is not <i>t</i>, but the beginning of the rest.</>}
        </p>
        <p className="big">{leaps.length ? `The arrival jumps at ${leaps.length === 1 ? "one place" : `${leaps.length} places`}, and her place never jumps.` : "Neither story jumps."}</p>
        {on[8] > 0 && <p>The rest at the finish makes no jump, for no place comes after it.</p>}
      </div>
    </>
  );
}
