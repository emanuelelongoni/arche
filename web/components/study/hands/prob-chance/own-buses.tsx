"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { Say, about } from "../prob-shared/parts";
import { views } from "./buses";
import "./chance.css";

const GIVEN = [
  { name: "three alike", n: [30, 30, 30] },
  { name: "one large", n: [6, 12, 72] },
  { name: "one empty", n: [0, 40, 50] },
  { name: "nearly alike", n: [28, 30, 32] },
];
const X = (v: number) => 20 + 3.1 * v;

/** Three buses on a beam: where it balances for the company, and where for the children. */
export default function OwnBuses() {
  const [n, put] = useState(GIVEN[1].n);
  const { all, mean, variance, inside } = views(n);
  const bus = (i: number) => <Scrub value={n[i]} min={0} max={90} step={2} px={5} label={`Children on bus ${i + 1}`} on={(v) => put(n.map((w, j) => (j === i ? v : w)))} />;
  return (
    <>
      <p>
        Three buses carry {bus(0)}, {bus(1)} and {bus(2)} children.
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.n.join() === n.join())} on={(i) => put(GIVEN[i].n)} label="Buses to begin with" />
      <div className="duo">
        <svg viewBox="0 0 320 236" className="art" role="img" aria-label={`The company balances at ${about(mean)}${inside === null ? "" : `, the children at ${about(inside)}`}`}>
          {([["the company", mean, () => 1 / 3], ["the children", inside, (v: number) => (all ? v / all : 0)]] as const).map(([name, at, weight], r) => {
            const y = 74 + 112 * r;
            // Equal numbers stand on each other.
            const seen = new Map<number, number>();
            return (
              <g key={name}>
                <path className="pc-floor" d={`M${X(0)} ${y}H${X(90)}`} />
                {n.map((v, i) => {
                  const h = 44 * Math.sqrt(weight(v));
                  const below = seen.get(v) ?? 0;
                  seen.set(v, below + h + 1);
                  return h > 0 && <rect key={i} className={r ? "pc-heap" : "pc-cell pc-cell--high"} x={X(v) - h / 2} y={y - below - h - 1} width={h} height={h} rx={2} />;
                })}
                {at !== null && <path className="pc-foot" d={`M${X(at)} ${y + 2}l-8 15h16z`} />}
                {at !== null && <text className="pc-tick pc-tick--on" x={X(at)} y={y + 34}>{about(at, 1).replace("about ", "")}</text>}
                <text className="pc-name" x={2} y={y - 58}>{name}</text>
              </g>
            );
          })}
        </svg>
        <Say tall={10.5} narrow={16}>
          {inside === null ? (
            <p className="big">Nobody is on a bus, so there is nobody to ask.</p>
          ) : (
            <>
              <p className="big">{variance < 1e-9 ? "Both say the same." : `The children report ${about(inside - mean, 1)} more.`}</p>
              <p>
                {variance < 1e-9
                  ? `Each bus carries ${mean} children, so it does not matter who is asked.`
                  : `The company says ${about(mean, 1)}, and the children say ${about(inside, 1)}. The variance is ${about(variance, 1)}, and divided by the first average it gives the difference.`}
              </p>
              {n.includes(0) && <p>No child tells you about the empty bus.</p>}
            </>
          )}
        </Say>
      </div>
    </>
  );
}
