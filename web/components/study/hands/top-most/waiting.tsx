"use client";

import { useMemo, useRef, useState } from "react";
import { Choose, Grip, Scrub } from "../kit";
import { clamp, dec } from "../numbers";
import { Said, graph, round } from "../ana-shared/plot";
import { MOST, ROWS, wait } from "./stage";

const [L, R] = [36, 444];
const X = (x: number) => L + x * (R - L);
const Y = (v: number) => 190 - v * 160;
/** Stages on a scale on which equal steps multiply. */
const S = (N: number) => 400 - (Math.log(N) / Math.log(MOST)) * 150;

/** At one point after the other: from which stage on does nothing much happen any more? */
export default function Waiting() {
  const [at, setAt] = useState(0);
  const [e, setE] = useState(10);
  const [x, setX] = useState(0.8);
  const svg = useRef<SVGSVGElement>(null);
  const row = ROWS[at];
  const N = wait(row, x, e / 100);
  const steps = useMemo(() => {
    const xs = Array.from({ length: 401 }, (_, i) => i / 400);
    return xs.map((t) => [t, wait(row, t, e / 100)]);
  }, [row, e]);
  const put = (v: number) => setX(clamp(Math.round(v * 100) / 100, 0, 1));
  const n = N || MOST;
  const lonely = (at === 0 && x === 1) || (at === 1 && x === 0);
  return (
    <>
      <Choose names={ROWS.map((r) => r.name)} at={at} on={setAt} label="A sequence of functions" />
      <p>
        Allow an error of <Scrub value={e} min={1} max={50} px={10} label="The error in hundredths" show={(v) => dec(v / 100)} on={setE} />, and pull the point.
      </p>
      <div className="duo">
        <svg ref={svg} viewBox="0 0 460 440" className="art art--square" role="group" aria-label={`${N ? `The function of the stage ${N}, the first that is good enough at the point ${dec(x)}` : `The function of the stage ${MOST}, which is not yet good enough at the point ${dec(x)}`}, and below it how long each point has to wait, as far as this is at most ${MOST} stages`}>
          <rect className="rl-field" x={L} y={30} width={R - L} height={160} />
          <path className="rl-pale" d={graph((t) => row.f(1, t), X, Y, 0, 1, 200)} />
          <path className="rl-a" d={graph((t) => row.f(n, t), X, Y, 0, 1, at === 1 ? 2 * n : 1200)} />
          <text x={L + 4} y={22} className="rl-left">
            stage {n}
          </text>
          <path className="axis" d={`M${L} 190H${R}`} />
          <path className="rl-dash" d={`M${round(X(x))} 30V400`} />
          <text x={L + 4} y={238} className="rl-left">
            how long each point waits, up to {MOST}
          </text>
          <path className="axis" d={`M${L} 400H${R}`} />
          {steps.map(([t, k]) => k > 0 && <circle key={t} className="rl-dot--b" cx={round(X(t))} cy={round(S(k))} r={1.7} />)}
          {N > 0 && <circle className="rl-dot--ink" cx={round(X(x))} cy={round(S(N))} r={5} />}
          <Grip svg={svg} x={X(x)} y={190} now={x} min={0} max={1} says={dec(x)} kind="a" label="The point" move={(px) => put((px - L) / (R - L))} nudge={(d) => put(x + d * 0.01)} />
          <text x={X(0)} y={428}>
            0
          </text>
          <text x={X(1)} y={428}>
            1
          </text>
        </svg>
        <Said tall="13em">
          <p className="big">{N ? `At ${dec(x)} the stage ${N} is good enough.` : `At ${dec(x)} even the stage ${MOST} is not good enough.`}</p>
          <p>
            {lonely
              ? `At this point nothing ever happens. But look at the points beside it: they wait longer and longer, and no stage serves for all of them.${at === 0 ? " Here the limit jumps." : " Yet the limit is 0 everywhere, without a jump."}`
              : at === 2
                ? "One stage is good enough for all points together, the one that is needed at 1. This is so for every error, since the values at the stage n are at most 1/n. So the limit is continuous."
                : `Near this point one stage serves for all: take the longest wait in a small interval around it. ${at === 0 ? "The wait can stay the same for a while, but towards 1 it grows without bound." : "The wait can stay the same for a while, but towards 0 it grows without bound."}`}
          </p>
        </Said>
      </div>
    </>
  );
}
