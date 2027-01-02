"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { count } from "../grp-permutations/draw";
import { upTo } from "../grp-permutations/perm";
import { type Graph, circle, joined, kept, line, missing, ring } from "./graph";
import { Net, usePairs } from "./net";

const lines = (n: number, l: string): Graph => ({ n, l: l.split(" ").map((e) => line(+e[0], +e[1])) });
const TRIES: { name: string; g: Graph; h: Graph }[] = [
  { name: "the star", g: missing(ring(5)), h: ring(5) },
  { name: "a cube", g: lines(8, "01 02 04 13 15 23 26 37 45 46 57 67"), h: lines(8, "01 12 23 34 45 56 67 07 03 25 47 16") },
  { name: "one line fewer", g: lines(5, "03 13 14 24"), h: ring(5) },
  { name: "nine lines each", g: lines(6, "01 12 02 34 45 35 03 14 25"), h: lines(6, "01 03 05 21 23 25 41 43 45") },
];

/** One graph is laid on another: its points are exchanged until its lines lie on lines. */
export default function Overlay() {
  const [i, choose] = useState(0);
  const [p, put] = useState(upTo(5));
  const [moves, count1] = useState(0);
  const { g, h } = TRIES[i];
  const two = usePairs((a, b) => {
    put(p.map((x) => (x === a ? b : x === b ? a : x)));
    count1(moves + 1);
  });
  const take = (j: number) => {
    two.drop();
    choose(j);
    put(upTo(TRIES[j].g.n));
    count1(0);
  };
  const seats = circle(g.n, 200, 160, 118);
  const good = kept(g, h, p);
  const k = good.filter(Boolean).length;
  const all = k === good.length;
  const extra = h.l.find(([a, b]) => !joined(g, p.indexOf(a), p.indexOf(b)));
  const shape: Graph = { n: g.n, l: g.l.map(([a, b]) => line(p[a], p[b])) };
  const map = upTo(g.n).map((x) => `${x} ↦ ${p[x]}`).join(", ");
  return (
    <>
      <p>The wide grey lines are a second graph, and its points are the places on the circle, named outside. Press two points of the first graph to let them exchange their places.</p>
      <Choose names={TRIES.map((x) => x.name)} at={i} on={take} label="Which graph" />
      <div className="duo">
        <Net
          g={shape}
          at={seats}
          W={400}
          H={320}
          press={two.press}
          held={two.held}
          names={(y) => p.indexOf(y)}
          line={(j) => (good[j] ? "" : "pway--other")}
          label={`The points on the places: ${map}`}
          under={
            <>
              {h.l.map(([a, b]) => (
                <path key={`${a} ${b}`} className="pway pway--under" d={`M${seats[a].join(" ")}L${seats[b].join(" ")}`} />
              ))}
              {circle(g.n, 200, 166, 148).map(([x, y], j) => (
                <text key={j} x={x} y={y} className="small">
                  {j}
                </text>
              ))}
            </>
          }
        />
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">{all ? (extra ? "All neighbours go to neighbours, and yet no isomorphism." : "An isomorphism.") : `${k} of ${good.length} lines lie on grey lines.`}</p>
          <p>
            {all
              ? `${map}. ${extra ? `This map is a homomorphism, and bijective. But the places ${extra[0]} and ${extra[1]} are neighbours, and the points on them are not.` : "Neighbours go to neighbours, and those who are not neighbours go to those who are not."}`
              : `The orange ${good.length - k === 1 ? "line leads" : "lines lead"} to places that are not neighbours.`}
          </p>
          {!all && i === 3 && moves > 2 && <p>Both graphs have six points and nine lines, and every point has three neighbours. Do you still believe that it can be done?</p>}
          {moves > 0 && (
            <p className="hands__acts">
              <span className="lab">{count(moves, "exchange")}</span>
              <button type="button" className="btn" onClick={() => take(i)}>Begin again</button>
            </p>
          )}
        </div>
      </div>
    </>
  );
}
