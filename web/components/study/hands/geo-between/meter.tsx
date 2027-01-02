"use client";

import { useState } from "react";
import { Choose, Scrub, signed } from "../kit";
import { FOUR, T, verdict, type Light } from "./lights";
import "./between.css";

const GIVEN: { name: string; m: Light }[] = [
  { name: "red", m: [1, 0, 0] },
  { name: "green", m: [0, 1, 0] },
  { name: "blue", m: [0, 0, 1] },
];

/** A meter of the reader's own, read at four lamps and at the light T. */
export default function Meter() {
  const [m, set] = useState<Light>(GIVEN[0].m);
  const v = verdict(m);
  const all = [...v.lamps, v.t];
  const [lo, hi] = [Math.min(...all), Math.max(...all)];
  const x = (r: number) => (lo === hi ? 230 : Number((70 + (340 * (r - lo)) / (hi - lo)).toFixed(2)));
  const rows = [...FOUR.map((l, i) => ({ name: l.name, r: v.lamps[i] })), { name: "T", r: v.t }];
  const up = v.t >= v.hi;
  return (
    <>
      <p>The meter adds the three shares, each times a number of yours. Find numbers that prove that T is no mixture of the lamps.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => String(g.m) === String(m))} on={(i) => set(GIVEN[i].m)} label="A meter to begin with" />
      <div className="duo">
        <svg viewBox="0 0 460 290" className="art" role="img" aria-label={rows.map((r) => `${r.name} reads ${r.r}`).join(", ")}>
          <rect className="geo-range" x={x(v.lo) - 5} y={12} width={x(v.hi) - x(v.lo) + 10} height={250} rx={5} />
          {rows.map((r, i) => {
            const y = 36 + 50 * i;
            return (
              <g key={r.name}>
                <text className="geo-tag" x={22} y={y + 7}>{r.name}</text>
                <path className="guide" d={`M48 ${y}H442`} />
                <circle cx={x(r.r)} cy={y} r={i === 4 ? 9 : 7} className={i === 4 ? "geo-zero" : "dot-a"} />
                <text x={x(r.r)} y={y - 14}>{signed(r.r)}</text>
              </g>
            );
          })}
        </svg>
        <div className="duo__say">
          <p className="geo-meter">
            {(["red", "green", "blue"] as const).map((c, i) => (
              <span key={c}>
                {i > 0 && "+ "}
                <Scrub value={m[i]} min={-5} max={5} label={`The number for ${c}`} on={(k) => set(m.map((o, j) => (j === i ? k : o)) as unknown as Light)} /> · {c}
              </span>
            ))}
          </p>
          <div aria-live="polite" className="geo-say" style={{ "--say": "11em" } as React.CSSProperties}>
            <p className="big">{{ blind: "This meter reads the same everywhere.", between: "This meter proves nothing.", edge: `Only ${v.same.join(" and ")} reads the same as T.`, beyond: "T is no mixture of the lamps." }[v.kind]}</p>
            <p>
              {v.kind === "blind"
                ? "The three shares always have the sum 10. So it cannot tell one light from another."
                : v.kind === "between"
                  ? `The lamps read from ${signed(v.lo)} to ${signed(v.hi)}, and T reads ${signed(v.t)}. So does many a mixture.`
                  : v.kind === "edge"
                    ? `T reads ${signed(v.t)}, and no lamp reads ${up ? "more" : "less"}. A mixture with this reading gets light from ${v.same[0]} alone, and T is not ${v.same[0]}. So this is a proof as well.`
                    : `T reads ${signed(v.t)}, and every lamp reads ${up ? `at most ${signed(v.hi)}` : `at least ${signed(v.lo)}`}. So every mixture does too.`}
            </p>
          </div>
        </div>
      </div>
    </>
  );
}
