"use client";

import { useState, type KeyboardEvent } from "react";
import { EDGES, TRIANGLES, group, sides, tree } from "./pattern";
import "./sheaves.css";

const P = [0, 1, 2, 3, 4].map((i) => {
  const t = ((i * 72 - 90) * Math.PI) / 180;
  return [160 + 125 * Math.cos(t), 160 + 125 * Math.sin(t)].map((v) => v.toFixed(1));
});
const start = [[0, 1], [1, 2], [2, 3], [3, 4], [0, 4], [0, 2]].map((e) => e.join());
const name = (t: number[]) => t.map((v) => v + 1).join(" ");

/** The reader draws a pattern of overlaps, and the page computes its group for the whole numbers. */
export default function OwnPattern() {
  const [on, draw] = useState(EDGES.map((e) => start.includes(e.join())));
  const [marked, fill] = useState<string[]>(["0,1,2"]);
  const can = TRIANGLES.filter((t) => sides(t).every((e) => on[e]));
  const filled = can.filter((t) => marked.includes(t.join()));
  const thick = tree(on);
  const g = group(on, filled);
  const flip = (e: number) => {
    const now = on.map((v, i) => (i === e ? !v : v));
    draw(now);
    fill(marked.filter((m) => sides(m.split(",").map(Number)).every((s) => now[s])));
  };
  return (
    <>
      <p>Five sets. Press an edge to say that two of them meet, or that they do not.</p>
      <div className="duo duo--even">
        <svg viewBox="0 0 320 320" className="art art--square" role="group" aria-label="Your pattern">
          {filled.map((t) => (
            <polygon key={t.join()} className="full" points={t.map((v) => P[v].join()).join(" ")} />
          ))}
          {EDGES.map(([i, j], e) => (
            <g
              key={e}
              className="wire"
              role="button"
              tabIndex={0}
              aria-pressed={on[e]}
              aria-label={`Sets ${i + 1} and ${j + 1} meet`}
              onClick={() => flip(e)}
              onKeyDown={(k: KeyboardEvent) => {
                if (k.key !== "Enter" && k.key !== " ") return;
                k.preventDefault();
                flip(e);
              }}
            >
              <path className="wire__hit" d={`M${P[i].join(" ")}L${P[j].join(" ")}`} />
              <path className={on[e] ? (thick[e] ? "wire__on wire__on--tree" : "wire__on") : "wire__off"} d={`M${P[i].join(" ")}L${P[j].join(" ")}`} />
            </g>
          ))}
          {P.map(([x, y], i) => (
            <g key={i} transform={`translate(${x} ${y})`} style={{ pointerEvents: "none" }}>
              <circle className="set-point" r={15} />
              <text y={6}>{i + 1}</text>
            </g>
          ))}
        </svg>
        <div>
          <p>{can.length ? "Which triangles are filled? That is, which three sets have a common point?" : "There is no triangle that could be filled."}</p>
          {can.length > 0 && (
            <div className="choose" role="group" aria-label="Filled triangles">
              {can.map((t) => (
                <button key={t.join()} type="button" aria-pressed={filled.includes(t)} onClick={() => fill(filled.includes(t) ? marked.filter((m) => m !== t.join()) : [...marked, t.join()])}>
                  {name(t)}
                </button>
              ))}
            </div>
          )}
          <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
            <p className="big">
              {g.left === 0 ? (
                "The group is 0. Nothing obstructs."
              ) : (
                <>
                  The group is ℤ{g.left > 1 && <sup>{g.left}</sup>}.
                </>
              )}
            </p>
            <p>
              Your table has {g.edges} {g.edges === 1 ? "number" : "numbers"}, one for each edge.{g.zero > 0 && ` With heights you can make ${g.zero === 1 ? "one of them" : `${g.zero} of them`} 0, on the thick edges.`}
            </p>
            {filled.length > 0 && (
              <p>
                {filled.length === 1 ? "The filled triangle gives one condition for the others." : `The ${filled.length} filled triangles give ${g.bound === filled.length ? `${g.bound} conditions` : `only ${g.bound} conditions, since the rest follows from these`}.`}
              </p>
            )}
            {g.edges > 0 && (
              <p>
                So {g.edges} − {g.zero}
                {g.bound > 0 && ` − ${g.bound}`} = {g.left} {g.left === 1 ? "is" : "are"} left.
              </p>
            )}
          </div>
        </div>
      </div>
    </>
  );
}
