"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { count, listed } from "../grp-shared/board";
import { BUILDERS, fixedBy, howMany, total, twins } from "./pieces";
import "./pieces.css";

const FIRST = {
  build: [[1, 0, 1, 0], [2, 1, 0, 0, 0]],
  twin: [[2, 0, 0, 1], [0, 1, 1, 1, 0]],
};

/** An action put together from orbits. `build` counts the actions with as many points, `twin` looks for others with the same fixed points. */
export default function OwnPieces({ show = "build" }: { show?: "build" | "twin" }) {
  const [at, choose] = useState(show === "twin" ? 1 : 0);
  const [all, put] = useState(FIRST[show]);
  const b = BUILDERS[at];
  const n = all[at];
  const points = total(b, n);
  const others = twins(b, n);
  const said = (m: number[]) => (m.some(Boolean) ? m.flatMap((c, i) => (c ? [`${c} with stabiliser ${b.kinds[i].stays}`] : [])).join(" and ") : "nothing at all");
  return (
    <>
      <p>{show === "build" ? "Build an action: say how many orbits of each type it shall have." : "Build an action of either group, and look at the points that each element leaves in place."}</p>
      <Choose names={BUILDERS.map((x) => x.name)} at={at} on={choose} label="Which group" />
      <div className="duo">
        <div className="pieces">
          {b.kinds.map((k, i) => (
            <div key={i}>
              <span>
                <Scrub value={n[i]} min={0} max={3} px={26} label={`Orbits with ${count(k.points, "point")}, stabiliser ${k.stays}`} on={(v) => put(all.map((m, j) => (j === at ? m.map((x, l) => (l === i ? v : x)) : m)))} /> with {count(k.points, "point")}
                <small>stabiliser {k.stays}</small>
              </span>
              <span className="pieces__dots">
                {Array.from({ length: n[i] }, (_, o) => (
                  <i key={o}>
                    {Array.from({ length: k.points }, (_, d) => (
                      <b key={d} />
                    ))}
                  </i>
                ))}
              </span>
            </div>
          ))}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          {show === "build" ? (
            <>
              <p className="big">{points ? `${count(points, "point")} in ${count(n.reduce((s, x) => s + x, 0), "orbit")}.` : "The empty set. That is an action too."}</p>
              <p>
                {b.name} has {count(howMany(b, points), "action")} on {count(points, "point")}, up to the names of the points, and yours is one of them.
              </p>
              <p>{b.kinds.some((k, i) => k.points === points && !n[i]) && points > 1 ? "Another one has a single orbit." : points && n.filter(Boolean).length === 1 && Math.max(...n) === 1 ? "Yours has a single orbit: it is transitive." : ""}</p>
            </>
          ) : (
            <>
              <p className="big">
                Points left in place: {b.tests.map((t, i) => `${fixedBy(b, n)[i]} by ${t}`).join(", ")}.
              </p>
              <p>
                {others.length
                  ? `These numbers do not tell what you built. ${others.length === 1 ? "One other action has" : `${others.length} other actions have`} the same, with these orbits: ${others.map(said).join("; or ")}.`
                  : `No other action of ${b.name} has these numbers. ${points ? "Here they do tell what you built." : ""}`}
              </p>
              <p>{others.length ? `The points that no element moves tell them apart: ${n[0]} here, ${listed(others.map((m) => m[0]))} there.` : "Look for one that has a twin."}</p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
