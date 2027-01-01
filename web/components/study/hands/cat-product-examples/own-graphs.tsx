"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { count, toggled } from "../set-maps/words";
import { upTo } from "../set-numbers/counting";
import { ends, product, upright, type Graph } from "./graphs";
import "./own-graphs.css";

const PAIRS: { name: string; G: Graph; H: Graph }[] = [
  { name: "two paths", G: [1, 5], H: [1, 5] },
  { name: "with a loop at each point", G: [0, 1, 4, 5, 8], H: [0, 1, 4, 5, 8] },
  { name: "a circle and a path", G: [1, 5, 6], H: [1, 5] },
  { name: "loops only", G: [0, 4, 8], H: [1, 5] },
];
const at = (v: number) => 60 + v * 150;

/** Two graphs with three points of the reader's making, and their product. */
export default function OwnGraphs() {
  const [{ G, H }, set] = useState({ G: PAIRS[0].G, H: PAIRS[0].H });
  const all = product(G, H);
  const sides = all.filter(upright).length;
  const Table = ({ g, on, name }: { g: Graph; on: (g: Graph) => void; name: string }) => (
    <div className="edges">
      <p className="lab">The edges of {name}: from the row to the column</p>
      <div role="group" aria-label={`The edges of ${name}`}>
        <span />
        {upTo(3).map((j) => (
          <b key={j}>{j}</b>
        ))}
        {upTo(9).map((e) => {
          const [i, j] = ends(e);
          return [
            j === 0 && <b key={`r${i}`}>{i}</b>,
            <button key={e} type="button" aria-pressed={g.includes(e)} aria-label={`${name}: an edge from ${i} to ${j}`} onClick={() => on(toggled(g, e))}>
              {g.includes(e) ? "→" : ""}
            </button>,
          ];
        })}
      </div>
    </div>
  );
  return (
    <>
      <p>Two graphs, each with the points 0, 1, 2. Press a square to draw an edge or to take it away.</p>
      <Choose names={PAIRS.map((p) => p.name)} at={PAIRS.findIndex((p) => p.G.join() === G.join() && p.H.join() === H.join())} on={(i) => set({ G: PAIRS[i].G, H: PAIRS[i].H })} label="Two graphs" />
      <div className="duo">
        <svg viewBox="0 0 420 450" className="art art--square wedges" role="img" aria-label={`The product has ${count(all.length, "edge")}`}>
          {upTo(3).map((v) => (
            <g key={v}>
              <text x={at(v)} y={446}>
                {v}
              </text>
              <text x={8} y={at(2 - v) + 6}>
                {v}
              </text>
            </g>
          ))}
          {all.map(({ from, to }, i) => {
            const [x, y, u, w] = [at(from[0]), at(2 - from[1]), at(to[0]), at(2 - to[1])];
            const l = Math.hypot(u - x, w - y);
            if (!l) return <path key={i} d={`M${x - 6} ${y - 10}c-20 -34 32 -34 12 0m-1 -9l1 9l8 -5`} />;
            const [dx, dy] = [(u - x) / l, (w - y) / l];
            // Edges there and back bend to different sides, and long ones pass beside the points between.
            const bend = l > 160 && l !== Math.hypot(150, 150) ? 34 : 14;
            const r = (v: number) => Math.round(v * 10) / 10;
            const [a, b, c, d] = [r(x + dx * 13), r(y + dy * 13), r(u - dx * 13), r(w - dy * 13)];
            const [mx, my] = [r((x + u) / 2 - dy * bend), r((y + w) / 2 + dx * bend)];
            const h = Math.hypot(c - mx, d - my);
            const [ex, ey] = [(c - mx) / h, (d - my) / h];
            return <path key={i} d={`M${a} ${b}Q${mx} ${my} ${c} ${d}M${r(c - ex * 11 - ey * 5)} ${r(d - ey * 11 + ex * 5)}L${c} ${d}L${r(c - ex * 11 + ey * 5)} ${r(d - ey * 11 - ex * 5)}`} />;
          })}
          {upTo(9).map((i) => (
            <circle key={i} cx={at(i % 3)} cy={at(Math.floor(i / 3))} r={7} />
          ))}
        </svg>
        <div>
          <Table g={G} name="G" on={(g) => set({ G: g, H })} />
          <Table g={H} name="H" on={(h) => set({ G, H: h })} />
        </div>
      </div>
      <p className="lab">G × H: to the right the point of G, upwards the point of H.</p>
      <div className="duo__say" style={{ "--say": "8.5em" } as React.CSSProperties} aria-live="polite">
        <p className="big">{G.length && H.length ? `${count(G.length, "edge")} of G, ${H.length} of H, and ${all.length} in the product.` : "No edge at all in the product."}</p>
        <p>
          {!all.length
            ? "An edge of the product needs an edge of each. One graph without edges is enough, and all nine points stand alone."
            : sides
              ? `${sides === 1 ? "One of them goes" : `${sides} of them go`} straight across or straight up. Each needs a loop: while one entry moves along an edge, the other has to stay, and to stay is an edge too, from a point to itself.`
              : "None goes straight across or straight up. For that one entry would have to stay where it is while the other moves, and without a suitable loop it has no edge to do so. Draw one."}
        </p>
      </div>
    </>
  );
}
