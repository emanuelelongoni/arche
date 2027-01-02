"use client";

import { useState } from "react";
import { both, full, press, state } from "./rails";
import "./choice.css";

const SIZES = [3, 2, 4];
const TOWNS = ["A", "B", "C"];
const CAPITAL = [320, 34];
const WIDTH = 640 / SIZES.reduce((a, b) => a + b);
const stations = SIZES.map((n, i) => Array.from({ length: n }, (_, j) => [WIDTH * (SIZES.slice(0, i).reduce((a, b) => a + b, 0) + j + 0.5), 172]));
const towns = stations.map((s) => [(s[0][0] + s[s.length - 1][0]) / 2, 296]);

/** Three towns with their stations and the capital. The reader takes lines away until a spanning tree is left. */
export default function Railway() {
  const [rails, set] = useState(() => full(SIZES));
  const { round, cut, lost } = state(rails);
  const tree = round < 0 && cut < 0 && lost < 0;
  const chosen = rails.map(both);
  const lines = rails.flat(2).filter(Boolean).length;
  return (
    <>
      <svg viewBox="0 0 640 326" className="art rails" role="group" aria-label="The capital, three towns and their stations">
        {rails.map((t, i) =>
          t.map((s, j) =>
            ([0, 1] as const).map((k) => {
              const [x, y] = stations[i][j];
              const [u, v] = k ? CAPITAL : towns[i];
              const what = `The line from station ${j + 1} of town ${TOWNS[i]} to the ${k ? "capital" : "town"}`;
              const go = () => set(press(rails, i, j, k));
              return (
                <g
                  key={`${i}${j}${k}`}
                  className="rails__line"
                  role="button"
                  tabIndex={0}
                  aria-pressed={s[k]}
                  aria-label={what}
                  data-on={s[k] || undefined}
                  data-both={(tree && s[0] && s[1]) || undefined}
                  onClick={go}
                  onKeyDown={(e) => {
                    if (e.key !== "Enter" && e.key !== " ") return;
                    e.preventDefault();
                    go();
                  }}
                >
                  <path className="rails__hit" d={`M${x} ${y}L${x + (u - x) * 0.8} ${y + (v - y) * 0.8}`} />
                  <path className="rails__rail" d={`M${x} ${y}L${u} ${v}`} />
                </g>
              );
            }),
          ),
        )}
        {stations.flatMap((t, i) => t.map(([x, y], j) => <circle key={`${i}${j}`} className="rails__station" cx={x} cy={y} r="9" data-both={(tree && chosen[i][0] === j) || undefined} />))}
        {towns.map(([x, y], i) => (
          <g key={i} className="rails__town">
            <circle cx={x} cy={y} r="20" />
            <text x={x} y={y + 7}>
              {TOWNS[i]}
            </text>
          </g>
        ))}
        <g className="rails__town">
          <rect x={CAPITAL[0] - 48} y={CAPITAL[1] - 20} width="96" height="40" rx="20" />
          <text x={CAPITAL[0]} y={CAPITAL[1] + 6}>
            capital
          </text>
        </g>
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "5.4em" } as React.CSSProperties}>
        <p className="big">
          {tree ? "No round trip, and every place can be reached." : lost >= 0 ? `A station of town ${TOWNS[lost]} has lost both lines.` : cut >= 0 ? `Town ${TOWNS[cut]} is cut off from the capital.` : `There is a round trip through town ${TOWNS[round]}.`}
        </p>
        <p>{tree ? `${lines} lines are left. One station of each town is marked.` : `${lines} lines are there. Press a line to take it away or to bring it back.`}</p>
      </div>
      <div className="hands__acts">
        <button type="button" className="drill__link" onClick={() => set(full(SIZES))}>
          All lines again
        </button>
      </div>
    </>
  );
}
