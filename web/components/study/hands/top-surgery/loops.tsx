"use client";

import { useRef, useState, type CSSProperties } from "react";
import { Choose, Grip } from "../kit";
import { clamp } from "../numbers";
import { Say } from "./say";
import { HIGH, HOLES, RIM, WALKS, WIDE, blocked, crossings, edges, letters, meaning, move, spell, type P } from "./walks";
import "./walks.css";

const EDGE = 14;
const at = (p: P) => p.map((v) => Math.round(v * 10) / 10).join(" ");

/** The reader pulls the corners of a closed walk on a sheet with two holes and reads the word that it spells. */
export default function Loops() {
  const svg = useRef<SVGSVGElement>(null);
  const [which, choose] = useState(0);
  const [walk, set] = useState(WALKS[0].walk);
  const word = spell(walk);
  const cut = blocked(walk);
  const meets = crossings(walk);
  const sides = edges(walk);
  const put = (i: number, x: number, y: number) => set(move(walk, i, clamp(x, EDGE, WIDE - EDGE), clamp(y, EDGE, HIGH - EDGE)));
  const bridges = meets.map(({ at: [x, y], over }) => {
    const [p, q] = sides[over];
    const len = Math.hypot(q[0] - p[0], q[1] - p[1]);
    const [dx, dy] = [((q[0] - p[0]) / len) * 11, ((q[1] - p[1]) / len) * 11];
    return `M${at([x - dx, y - dy])}L${at([x + dx, y + dy])}`;
  });

  return (
    <>
      <Choose
        names={WALKS.map((w) => (
          <Say key={w.name} of={w.name} />
        ))}
        at={which}
        on={(k) => {
          choose(k);
          set(WALKS[k].walk);
        }}
        label="The law to begin with"
      />
      <div className="duo duo--even">
        <svg ref={svg} viewBox={`0 0 ${WIDE} ${HIGH}`} className="art holed" role="group" aria-label={`A sheet with two holes and a closed walk with ${walk.length} corners`}>
          <rect className="holed__ground" width={WIDE} height={HIGH} rx={18} />
          {HOLES.map(([x, y], h) => (
            <g key={h}>
              <path className="holed__thread" d={`M${x} ${y}V0`} />
              <circle className="holed__hole" cx={x} cy={y} r={RIM} />
              <text x={x} y={y + 6} textAnchor="middle">
                {"ab"[h]}
              </text>
            </g>
          ))}
          <path className="holed__walk" d={`M${walk.map(at).join("L")}Z`} />
          {!cut &&
            bridges.map((d, k) => (
              <g key={k}>
                <path className="holed__gap" d={d} />
                <path className="holed__over" d={d} />
              </g>
            ))}
          {sides.map(([p, q], i) => {
            const turn = Math.round((Math.atan2(q[1] - p[1], q[0] - p[0]) * 180) / Math.PI);
            return <path key={i} className="holed__head" d="M-6 -6L4 0L-6 6" transform={`translate(${at([p[0] + 0.62 * (q[0] - p[0]), p[1] + 0.62 * (q[1] - p[1])])}) rotate(${turn})`} />;
          })}
          {walk.map(([x, y], i) => (
            <Grip
              key={i}
              svg={svg}
              x={Math.round(x * 10) / 10}
              y={Math.round(y * 10) / 10}
              now={Math.round(x)}
              min={EDGE}
              max={WIDE - EDGE}
              says={`${Math.round(x)} to the right, ${Math.round(HIGH - y)} up`}
              kind={i ? "a" : "b"}
              label={i ? `Corner ${i + 1}` : "The beginning"}
              move={(u, v) => put(i, u, v)}
              nudge={(d, upright) => put(i, x + (upright ? 0 : 10 * d), y - (upright ? 10 * d : 0))}
            />
          ))}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as CSSProperties}>
          {cut ? (
            <>
              <p className="big">Now the walk runs through a hole.</p>
              <p>There is no ground, so it is no walk on the sheet, and it spells nothing. Pull the corner on.</p>
            </>
          ) : (
            <>
              <p className="big">
                {word.length ? (
                  <>
                    Your walk spells <Say of={letters(word)} />.
                  </>
                ) : (
                  "Your walk crosses no thread."
                )}
              </p>
              <p>
                <Say of={meaning(word)} />
              </p>
              <p>
                {meets.length
                  ? `It meets itself ${meets.length === 1 ? "once" : `${meets.length} times`}. ${meets.length === 1 ? "There" : "Each time"} one strand needs a bridge.`
                  : "It does not meet itself, so it needs no bridge."}
              </p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
