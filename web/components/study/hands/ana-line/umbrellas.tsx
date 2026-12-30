"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { creep, lengths, type Open } from "./creep";
import "./line.css";

/** The way from 0 to 1 has twenty steps. The ends are whole numbers of steps, from -4 to 24, so they may lie outside the way. */
const N = 20;
const GIVEN: { name: string; all: Open[] }[] = [
  { name: "ends that touch", all: [[-2, 7], [7, 13], [12, 22]] },
  { name: "all dry", all: [[-1, 6], [5, 12], [11, 16], [15, 21]] },
  { name: "one on top of the other", all: [[3, 17], [4, 16], [5, 15]] },
];
const [L, S] = [150, 660];
const X = (x: number) => L + (x / N) * S;
const list = (o: number[]) => (o.length < 2 ? o.join("") : `${o.slice(0, -1).join(", ")} and ${o.at(-1)}`);

/** The reader's own open intervals over the way from 0 to 1. The page creeps along them, and says where it stops. */
export default function Umbrellas() {
  const [all, setAll] = useState<Open[]>(GIVEN[0].all);
  const svg = useRef<SVGSVGElement>(null);
  const { used, stop } = creep(all, N);
  const sum = lengths(all);
  const put = (i: number, end: 0 | 1, x: number) =>
    setAll(all.map((o, k) => (k !== i ? o : end ? [o[0], clamp(Math.round(x), o[0] + 1, 24)] : [clamp(Math.round(x), -4, o[1] - 1), o[1]])));
  const high = 66 + 5 * 36;
  const spare = all.map((_, i) => i + 1).filter((i) => !used.includes(i - 1));
  return (
    <>
      <p>Pull the ends of the open intervals. The page creeps from 0 to the right as far as they carry it.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.all.join() === all.join())} on={(i) => setAll(GIVEN[i].all)} label="Intervals to begin with" />
      <svg ref={svg} viewBox={`0 0 960 ${high + 40}`} className="art" role="group" aria-label={stop === null ? "Everything from 0 to 1 is covered" : `The point ${stop / N} is not covered`}>
        <path className="axis" d={`M${X(0)} ${high - 20}H${X(N)}`} />
        <path className="dry" d={`M${X(0)} ${high - 20}H${X(stop ?? N)}`} />
        <text x={X(0)} y={high + 14}>
          0
        </text>
        <text x={X(N)} y={high + 14}>
          1
        </text>
        {stop !== null && <path className="goal" d={`M${X(stop)} 20V${high - 20}`} />}
        {stop !== null && <circle className="drop" cx={X(stop)} cy={high - 20} r={8} />}
        {all.map(([u, v], i) => (
          <g key={i}>
            <path className={used.includes(i) ? "roof roof-on" : "roof"} d={`M${X(u)} ${40 + i * 36}H${X(v)}`} />
            <text x={X(24) + 18} y={46 + i * 36} data-start="">
              {i + 1}
            </text>
            <Grip svg={svg} x={X(u)} y={40 + i * 36} now={u / N} min={-4 / N} max={(v - 1) / N} kind="a" label={`Left end of interval ${i + 1}`} move={(px) => put(i, 0, ((px - L) / S) * N)} nudge={(d) => put(i, 0, u + d)} />
            <Grip svg={svg} x={X(v)} y={40 + i * 36} now={v / N} min={(u + 1) / N} max={24 / N} kind="b" label={`Right end of interval ${i + 1}`} move={(px) => put(i, 1, ((px - L) / S) * N)} nudge={(d) => put(i, 1, v + d)} />
          </g>
        ))}
      </svg>
      <p className="hands__acts">
        <button type="button" className="drill__link" disabled={all.length === 5} onClick={() => setAll([...all, [8, 12]])}>
          One more
        </button>
        <button type="button" className="drill__link" disabled={!all.length} onClick={() => setAll(all.slice(0, -1))}>
          Take the last one away
        </button>
      </p>
      <div className="duo__say" aria-live="polite" style={{ "--say": "8.4em" } as React.CSSProperties}>
        <p className="big">{stop === null ? "Everything from 0 to 1 is dry." : `Nobody covers ${dec(stop / N, 2)}.`}</p>
        <p>
          {stop === null
            ? `The creeping used ${used.length === 1 ? "only interval" : "the intervals"} ${list(used.map((i) => i + 1))}${spare.length ? ` and left out ${list(spare)}` : ""}.`
            : !all.length
              ? "There is no interval at all."
              : used.length
                ? `Interval ${used.at(-1)! + 1} ends there, and its end does not belong to it.${all.some(([u]) => u === stop) ? " Another one begins there, and its end does not belong to it either." : ""}`
                : "No interval begins to the left of 0 and ends to the right of it. The point 0 has to be covered as well."}
        </p>
        <p>
          The lengths together are {dec(sum / N, 2)}. {stop === null ? "This is more than 1, as it must be." : sum > N ? "This is more than 1, and still it is not enough." : "With these lengths they could not be enough, wherever they lay."}
        </p>
      </div>
    </>
  );
}
