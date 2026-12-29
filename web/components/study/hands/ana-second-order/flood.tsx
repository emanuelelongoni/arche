"use client";

import { useMemo, useState } from "react";
import { Choose, Scrub } from "../kit";
import { Act, Said } from "../ana-shared/plot";
import { N, change, edges, flooded, island, kind, lower, ring, type Kind } from "./water";

const [O, S] = [52, 73];
const X = (i: number) => O + S * i;
const Y = (j: number) => O + S * j;
const SIGN: Record<Kind, string> = { pit: "pit", pass: "pass", peak: "peak", plain: "" };
const NAME: Record<Kind, string> = { pit: "It is a pit.", pass: "It is a pass.", peak: "It is a peak.", plain: "Nothing special." };

/** Water rises over a surface of triangles, one corner after the other, and the flooded part is counted. */
export default function Flood() {
  const [k, setK] = useState(0);
  const [seed, setSeed] = useState(3);
  const [n, setN] = useState(0);
  const world = useMemo(() => (k === 0 ? island(seed) : ring(seed)), [k, seed]);
  const all = world.height.length;
  const [c, e, t] = flooded(world, n);
  const tell = world.height.map((h, v) => (h <= n ? kind(lower(world, v)) : null));
  const count = (what: Kind) => world.height.reduce((s, h, v) => s + (tell[v] === what ? (what === "pass" ? -change(lower(world, v)) : 1) : 0), 0);
  const last = world.height.indexOf(n);
  const wet = (v: number) => world.height[v] <= n;
  const go = (f: () => void) => {
    f();
    setN(0);
  };
  return (
    <>
      <Choose names={["an island", "a ring"]} at={k} on={(i) => go(() => setK(i))} label="The surface" />
      <div className="duo">
        <svg viewBox="0 0 470 470" className="art art--square" role="img" aria-label={`${world.name} with ${n} of ${all} corners under water`}>
          {world.faces.map((f, i) => {
            const p = f.map((v) => world.at[v]);
            if (!f.every(wet) || p.some((q) => !q)) return null;
            const q = p as [number, number][];
            if (q.some((a) => q.some((b) => Math.abs(a[0] - b[0]) > 1 || Math.abs(a[1] - b[1]) > 1))) return null;
            return <path key={i} className="rl-wash" d={`M${q.map((a) => `${X(a[0])} ${Y(a[1])}`).join("L")}Z`} />;
          })}
          {edges(world.faces).map(([a, b]) => {
            const [p, q] = [world.at[a], world.at[b]];
            const cls = wet(a) && wet(b) ? "rl-a" : "rl-thin";
            if (!p || !q) {
              const r = (p ?? q)!;
              const [dx, dy] = [r[0] === 0 ? -1 : r[0] === N - 1 ? 1 : 0, r[1] === 0 ? -1 : r[1] === N - 1 ? 1 : 0];
              return <path key={`${a} ${b}`} className={cls} d={`M${X(r[0])} ${Y(r[1])}l${34 * dx} ${34 * dy}`} />;
            }
            const d = [q[0] - p[0], q[1] - p[1]].map((v) => (Math.abs(v) > 1 ? -Math.sign(v) : v));
            if (d[0] === q[0] - p[0] && d[1] === q[1] - p[1]) return <path key={`${a} ${b}`} className={cls} d={`M${X(p[0])} ${Y(p[1])}L${X(q[0])} ${Y(q[1])}`} />;
            return <path key={`${a} ${b}`} className={cls} d={`M${X(p[0])} ${Y(p[1])}l${32 * d[0]} ${32 * d[1]}M${X(q[0])} ${Y(q[1])}l${-32 * d[0]} ${-32 * d[1]}`} />;
          })}
          {world.at.map(
            (p, v) =>
              p && (
                <g key={v}>
                  <circle className={v === last ? "rl-dot--b" : wet(v) ? "rl-dot" : "rl-open"} cx={X(p[0])} cy={Y(p[1])} r={13} />
                  <text x={X(p[0])} y={Y(p[1]) + 5} textAnchor="middle" style={{ fontSize: 13, fill: wet(v) ? "var(--paper, #fff)" : undefined }}>
                    {world.height[v]}
                  </text>
                  {tell[v] && tell[v] !== "plain" && (
                    <text x={X(p[0]) + 15} y={Y(p[1]) - 13} style={{ fontSize: 14, fontStyle: "italic" }}>
                      {SIGN[tell[v]!]}
                    </text>
                  )}
                </g>
              ),
          )}
        </svg>
        <Said tall="15em">
          <p className="big">
            {c} − {e} + {t} = {c - e + t}
          </p>
          <p>
            Under water: <Scrub value={n} min={0} max={all} px={9} label="How many corners are under water" on={setN} /> of {all} corners, with {e} edges and {t} triangles.
          </p>
          <p>{n === 0 ? "Everything is dry." : `The last corner has the height ${n}. ${last === N * N ? "It is the sea, the first pit." : NAME[kind(lower(world, last))]} The count has changed by ${String(change(lower(world, last))).replace("-", "−")}.`}</p>
          <p>
            Pits: {count("pit")}. Passes: {count("pass")}. Peaks: {count("peak")}.
          </p>
          <p className="hands__acts">
            <Act on={() => setN(n + 1)} off={n >= all}>
              Next corner
            </Act>
            <Act on={() => setN(all)} off={n >= all}>
              Flood it all
            </Act>
            <Act on={() => go(() => setSeed(seed + 1))}>Another land</Act>
          </p>
        </Said>
      </div>
      <p className="lab">{k === 0 ? "The numbers are the heights. All edges that leave the picture run to one corner, the sea, with the height 1." : "The numbers are the heights. An edge that leaves the picture on one side comes in on the other."}</p>
    </>
  );
}
