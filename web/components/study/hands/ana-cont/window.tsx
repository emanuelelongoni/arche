"use client";

import { useRef, useState } from "react";
import { Choose, Grip, Scrub, kept } from "../kit";
import { clamp, dec } from "../numbers";
import { arrive, average, clock, find, jumps, kilometre, long, pieces, spot, told, type Race } from "./race";
import "./cont.css";

const GIVEN = [
  { name: "three kilometres", pace: [126, 114, 174, 156, 174, 156], halves: 6 },
  { name: "the other day", pace: [174, 114, 174, 114, 174, 114], halves: 5 },
  { name: "faster and faster", pace: [186, 174, 162, 150, 138, 126], halves: 6 },
];
/** The reader's own run: the pace of each half kilometre, how many of them are run, and a rest. */
const own = kept<{ pace: number[]; halves: number; at: number; secs: number }>({ ...GIVEN[0], at: 3, secs: 60 });
const [L, STEP] = [70, 136];
const X = (km: number) => L + km * 2 * STEP;
const [BASE, SCALE] = [176, 0.62];
const [LOW, HIGH] = [240, 384];
const list = (o: string[]) => `${o.slice(0, -1).join(", ")} and ${o.at(-1)}`;

/** A run and a window of one kilometre that slides along it. `window`: which kilometre takes the average time. `rest`: the same with a rest. */
export default function Window({ show = "window" }: { show?: "window" | "rest" }) {
  const { pace, halves, at, secs } = own.use();
  const [x, setX] = useState(0);
  const svg = useRef<SVGSVGElement>(null);
  const resting = show === "rest";
  const n = resting ? 6 : halves;
  const r: Race = { pace: pace.slice(0, n), rest: resting && secs ? { at, secs } : undefined };
  const km = long(r);
  const start = Math.min(x, km - 1);
  const mean = average(r);
  const hit = find(r, mean);
  const all = pieces(r);
  const leaps = jumps(r);
  const values = all.flatMap((p) => [p.v0, p.v1]).concat(mean, leaps.map((j) => j.v));
  const [lo, hi] = [Math.min(...values) - 8, Math.max(...values) + 8];
  const Y = (v: number) => LOW + 130 - ((v - lo) / (hi - lo)) * 110;
  /** The marks at a jump never touch each other: together they are at most as high as the jump. */
  const mark = Math.min(6.5, ...leaps.map((j) => Math.abs(Y(j.v) - Y(j.after)) / 2));
  const whole = Array.from({ length: Math.floor(km) }, (_, i) => kilometre(r, i));
  const put = (i: number, s: number) => own.set({ pace: pace.map((p, j) => (j === i ? clamp(Math.round(s / 2) * 2, 90, 240) : p)) });
  const slide = (to: number) => setX(clamp(Math.round(to * 20) / 20, 0, km - 1));
  const side = kilometre(r, 0) < mean ? "faster" : "slower";
  return (
    <>
      <p>
        {resting ? (
          <>
            Your run once more, over three kilometres, now with a rest of <Scrub value={secs} min={0} max={120} step={30} px={24} label="Length of the rest, in seconds" on={(s) => own.set({ secs: s })} /> seconds at the lamp post at{" "}
            <Scrub value={at} min={1} max={5} px={26} label="Place of the lamp post" show={(h) => dec(h / 2, 1)} on={(h) => own.set({ at: h })} /> kilometres.
          </>
        ) : (
          "Make a run of your own: pull the time for each half kilometre up or down. Then slide the window of one kilometre along the way."
        )}
      </p>
      {!resting && <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.halves === halves && g.pace.slice(0, halves).join() === pace.slice(0, halves).join())} on={(i) => own.set({ pace: GIVEN[i].pace, halves: GIVEN[i].halves })} label="A run to begin with" />}
      {!resting && (
        <>
          {" "}
          <Choose names={["2½ kilometres", "3 kilometres"]} at={halves - 5} on={(i) => own.set({ halves: i + 5 })} label="Length of the run" />
        </>
      )}
      <svg ref={svg} viewBox="0 0 960 420" className="art" role="group" aria-label={`The time of each half kilometre: ${r.pace.map(clock).join(", ")}`}>
        <rect className="window-km" x={X(start)} y={22} width={2 * STEP} height={BASE - 22} />
        {r.pace.map((p, i) => (
          <g key={i}>
            <rect className="halfkm" x={X(i / 2) + 5} y={BASE - (p - 60) * SCALE} width={STEP - 10} height={(p - 60) * SCALE} />
            <text x={X(i / 2) + STEP / 2} y={BASE - ((p - 60) * SCALE < 36 ? (p - 60) * SCALE + 18 : 12)} className="over-bar">
              {clock(p)}
            </text>
          </g>
        ))}
        {r.rest && <path className="lamppost" d={`M${X(at / 2)} ${BASE}V40`} />}
        {r.rest && <circle className="found" cx={X(at / 2)} cy={34} r={8} />}
        <path className="axis" d={`M${X(0)} ${BASE}H${X(km)}`} />
        {[0, 1, 2, 3].filter((k) => k <= km).map((k) => (
          <text key={k} x={X(k)} y={BASE + 26}>
            {k}
          </text>
        ))}
        <path className="guide" d={`M${X(0)} ${Y(mean)}H${X(km - 1)}`} />
        <text x={X(km - 1) + 14} y={Y(mean) + 6} data-start="" className="num--goal">
          average {told(mean)}
        </text>
        {hit !== null && (
          <g>
            <path className="hit-line" d={`M${X(hit)} ${Y(mean)}V${LOW + 6}`} />
            <circle className="found" cx={X(hit)} cy={LOW + 6} r={7} />
          </g>
        )}
        {all.map((p) => (
          <path key={p.x0} className="hop hop-a shown" d={`M${X(p.x0)} ${Y(p.v0)}L${X(p.x1)} ${Y(p.v1)}`} />
        ))}
        {/* The marks at the jumps come last, so that nothing covers them. */}
        <circle className="dot-b" cx={X(start)} cy={Y(kilometre(r, start))} r={6} />
        {leaps.map((j) => (
          <g key={j.x}>
            <circle className="missing" cx={X(j.x)} cy={Y(j.after)} r={mark * 0.85} style={{ strokeWidth: mark * 0.3 }} />
            <circle className="taken" cx={X(j.x)} cy={Y(j.v)} r={mark} />
          </g>
        ))}
        <path className="guide" d={`M${X(start)} ${BASE}V${HIGH}`} />
        {r.pace.map((p, i) => (
          <Grip key={i} svg={svg} x={X(i / 2) + STEP / 2} y={BASE - (p - 60) * SCALE} now={p} min={90} max={240} says={`${clock(p)} minutes`} kind="a" label={`Half kilometre ${i + 1}`} move={(_, y) => put(i, 60 + (BASE - y) / SCALE)} nudge={(d) => put(i, p + d * 2)} />
        ))}
        <Grip svg={svg} x={X(start)} y={HIGH + 10} now={start} min={0} max={km - 1} kind="b" label="Where the window begins" move={(px) => slide((px - L) / (2 * STEP))} nudge={(d) => slide(start + d / 20)} />
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "8.4em" } as React.CSSProperties}>
        <p>
          The kilometre that begins at {dec(start, 2)} takes {clock(kilometre(r, start))}.
        </p>
        <p className="big">{hit === null ? "No kilometre takes the average time." : `The kilometre that begins at ${spot(hit)} takes exactly the average time.`}</p>
        <p>
          {hit !== null
            ? km === 3 && !r.rest
              ? `The three kilometres from marker to marker take ${list(whole.map(clock))}. ${whole.some((w) => Math.abs(w - mean) < 1e-7) ? "One of them is the average at once." : "At least one is above the average and at least one is below, and the window slides from the one to the other."}`
              : r.rest
                ? "This time a kilometre takes the average time even with the rest. Another run with a rest can miss it."
                : "This time there is one. But for two and a half kilometres one cannot be sure of it."
            : r.rest
              ? `The three kilometres from marker to marker take ${list(whole.map(clock))}. So the account is right: there are kilometres faster and slower than the average. But the rest makes the time of the window jump, by ${secs} seconds, and the average is left out.`
              : `Every kilometre is ${side} than the average. Two windows, side by side, leave half a kilometre over, and this one is ${side === "faster" ? "slow" : "fast"}.`}
        </p>
      </div>
    </>
  );
}
