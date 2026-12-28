"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { clamp } from "../numbers";
import "./dimension.css";

type Room = { n: number; u: number; w: number; d: number };
const GIVEN: { name: string; at: Room }[] = [
  { name: "7 and 7 in 10", at: { n: 10, u: 7, w: 7, d: 4 } },
  { name: "two planes in space", at: { n: 3, u: 2, w: 2, d: 1 } },
  { name: "two planes in dimension 4", at: { n: 4, u: 2, w: 2, d: 0 } },
];
const least = ({ n, u, w }: Room) => Math.max(0, u + w - n);
const most = ({ u, w }: Room) => Math.min(u, w);
const fit = (r: Room): Room => {
  const s = { ...r, u: Math.min(r.u, r.n), w: Math.min(r.w, r.n) };
  return { ...s, d: clamp(s.d, least(s), most(s)) };
};

/** How much two subspaces of given dimensions must share. They are drawn as spans of vectors of one basis. */
export default function RoomFor() {
  const [r, set] = useState(GIVEN[0].at);
  const { n, u, w, d } = r;
  const [lo, hi] = [least(r), most(r)];
  const cell = 900 / Math.max(n, 6);
  const x0 = 480 - (cell * n) / 2;
  const X = (i: number) => x0 + i * cell;
  const bar = (from: number, size: number, y: number, className: string) => size > 0 && <rect x={X(from) + 5} y={y} width={size * cell - 10} height={34} rx={9} className={className} />;
  const pull = (value: number, key: "n" | "u" | "w" | "d", label: string, [min, max]: [number, number]) => <Scrub value={value} min={min} max={max} px={22} label={label} on={(v) => set(fit({ ...r, [key]: v }))} />;
  return (
    <>
      <p>
        In a space of dimension {pull(n, "n", "Dimension of the space", [1, 12])}, let <i>U</i> have dimension {pull(u, "u", "Dimension of U", [0, n])} and <i>W</i> dimension {pull(w, "w", "Dimension of W", [0, n])}. Or begin with
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex(({ at }) => at.n === n && at.u === u && at.w === w)} on={(i) => set(GIVEN[i].at)} label="Dimensions to begin with" />
      <svg viewBox="0 0 960 210" className="art room" role="img" aria-label={`${n} basis vectors. U is spanned by the first ${u}, W by ${w} of them, and ${d} are in both.`}>
        {d > 0 && <rect x={X(u - d) + 1} y={8} width={d * cell - 2} height={194} rx={12} className="room__both" />}
        {bar(0, u, 26, "bar")}
        {bar(u - d, w, 150, "room__w")}
        {Array.from({ length: n }, (_, i) => (
          <text key={i} x={X(i) + cell / 2} y={113} className="cap">
            e{[...String(i + 1)].map((c) => "₀₁₂₃₄₅₆₇₈₉"[+c]).join("")}
          </text>
        ))}
        {u > 0 && (
          <text x={X(0) + 24} y={50} className="sym sym--on">
            U
          </text>
        )}
        {w > 0 && (
          <text x={X(u - d + w) - 26} y={174} className="sym sym--on">
            W
          </text>
        )}
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7em" } as React.CSSProperties}>
        <p className="big">{lo ? `They must share at least dimension ${lo}.` : "They need not share more than 0."}</p>
        <p>
          Here they share dimension {lo < hi ? pull(d, "d", "Dimension that they share", [lo, hi]) : d}, and together they fill {u} + {w} − {d} = {u + w - d} of {n}.{" "}
          {lo === hi
            ? hi === 0
              ? "One of them is only {0}."
              : "It cannot be otherwise, because one of them is the whole space."
            : d === lo
              ? lo
                ? "They cannot share less, because together they already fill the space."
                : "Nothing is shared but 0."
              : d === hi
                ? u === w
                  ? "Now they are the same subspace."
                  : `Now ${u < w ? "U lies in W" : "W lies in U"}. They cannot share more.`
                : "Pull them apart, as far as the space allows."}
        </p>
      </div>
    </>
  );
}
