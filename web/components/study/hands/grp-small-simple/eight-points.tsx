"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { listed } from "../grp-shared/board";
import { cyclesOf } from "../grp-shared/groups";
import { INFINITY, SQUARES, determinant, fraction } from "./eight";
import "./eight-points.css";

const name = (z: number) => (z === INFINITY ? "∞" : String(z));
const place = (z: number) => (z === INFINITY ? [160, 160] : [160 + 126 * Math.sin((2 * Math.PI * z) / 7), 160 - 126 * Math.cos((2 * Math.PI * z) / 7)]);
const told = (p: number[]) => {
  const all = cyclesOf(p);
  const go = all.filter((c) => c.length > 1).map((c) => [...c, c[0]].map(name).join(" → "));
  const stay = all.filter((c) => c.length === 1).map((c) => name(c[0]));
  return go.length ? go.join(", ") + (stay.length ? `, and ${listed(stay)} ${stay.length === 1 ? "stays" : "stay"}` : "") : "nothing moves";
};
export const odd = (p: number[]) => (p.length - cyclesOf(p).length) % 2 === 1;
const orderOf = (p: number[]) => cyclesOf(p).map((c) => c.length).reduce((a, b) => { let k = a; while (k % b) k += a; return k; }, 1);

/** The eight points, with arrows for one map and, if given, dotted lines for one that exchanges points in pairs. */
function Points({ arrows, swap }: { arrows: number[]; swap?: number[] }) {
  const line = (z: number, w: number, bend: number) => {
    const [[a, b], [u, v]] = [place(z), place(w)];
    const long = Math.hypot(u - a, v - b);
    const [dx, dy] = [(u - a) / long, (v - b) / long];
    const p = (s: number, side: number) => `${Math.round(a + s * dx - side * dy)} ${Math.round(b + s * dy + side * dx)}`;
    return `M${p(18, bend / 4)}Q${p(long / 2, bend)} ${p(long - 19, bend / 4)}`;
  };
  return (
    <svg viewBox="0 0 320 320" className="art eight" role="img" aria-label={told(arrows)}>
      <defs>
        <marker id="eight-tip" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="7" markerHeight="7" orient="auto">
          <path d="M0 0L10 5L0 10z" style={{ fill: "var(--canopy)", stroke: "none" }} />
        </marker>
      </defs>
      {arrows.map((w, z) => w !== z && <path key={z} d={line(z, w, 16)} markerEnd="url(#eight-tip)" />)}
      {swap?.map((w, z) => w > z && <path key={`s${z}`} className="swap" d={line(z, w, 0)} />)}
      {arrows.map((w, z) => {
        const [x, y] = place(z).map((v) => Math.round(v * 10) / 10);
        return (
          <g key={z}>
            <circle cx={x} cy={y} r={16} className={(swap ? swap[z] : w) === z ? "still" : undefined} />
            <text x={x} y={y}>
              {name(z)}
            </text>
          </g>
        );
      })}
    </svg>
  );
}

const GIVEN = [
  { name: "z + 1", m: [1, 1, 0, 1] },
  { name: "2z", m: [2, 0, 0, 1] },
  { name: "−1/z", m: [0, 6, 1, 0] },
  { name: "3z", m: [3, 0, 0, 1] },
];
/** A map of the reader's own on the eight points. */
function Own() {
  const [m, put] = useState([0, 6, 1, 1]);
  const d = determinant(m);
  const p = d ? fraction(m) : [];
  const square = SQUARES.includes(d);
  const entry = (i: number, label: string) => <Scrub value={m[i]} min={0} max={6} px={20} label={label} on={(v) => put(m.map((x, j) => (j === i ? v : x)))} />;
  return (
    <>
      <p>Choose the four numbers of a map, modulo 7. The point ∞ stands in the middle.</p>
      <Choose names={GIVEN.map((x) => x.name)} at={GIVEN.findIndex((x) => x.m.join() === m.join())} on={(i) => put(GIVEN[i].m)} label="A map to begin with" />
      <div className="duo">
        {d ? <Points arrows={p} /> : <Points arrows={[0, 1, 2, 3, 4, 5, 6, 7]} />}
        <div className="duo__say" aria-live="polite" style={{ "--say": "14em" } as React.CSSProperties}>
          <p className="big">
            z ↦ ({entry(0, "The number a")} z + {entry(1, "The number b")}) / ({entry(2, "The number c")} z + {entry(3, "The number d")})
          </p>
          {d ? (
            <>
              <p>{`${told(p)[0].toUpperCase()}${told(p).slice(1)}`}.</p>
              <p>
                Here ad − bc = {d}. {d === 1 ? "So the map is in the group." : square ? `This is a square, ${{ 2: "3²", 4: "2²" }[d]}. Divide all four numbers by ${{ 2: 3, 4: 2 }[d]}: the map stays the same, and now ad − bc = 1. So it is in the group.` : `This is not a square, and no common factor makes it 1. The map is not in the group. It is an odd permutation, and a simple group of order 168 has only even ones.`}
              </p>
              {square && <p>Its order is {orderOf(p)}.</p>}
            </>
          ) : (
            <p>Here ad − bc = 0. Top and bottom are multiples of each other, and this is no map of the eight points.</p>
          )}
        </div>
      </div>
    </>
  );
}

const Q = fraction([2, 0, 0, 1]);
/** What t could be on the other six points: a formula k/z, and only half of the numbers k are possible. */
function Last() {
  const [k, put] = useState(1);
  const t = fraction([0, k, 1, 0]);
  const inside = SQUARES.includes(k);
  const roots = t.flatMap((w, z) => (w === z ? [z] : []));
  const j = [0, 1, 2].find((i) => (k * [1, 4, 2][i]) % 7 === 6)!;
  return (
    <>
      <p>The arrows are q. Try the numbers k for t, whose exchanges are dotted.</p>
      <div className="duo">
        <Points arrows={Q} swap={t} />
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">
            t(z) = <Scrub value={k} min={1} max={6} px={26} label="The number k" on={put} /> / z
          </p>
          <p>For each k the dotted lines turn the arrows round: tqt⁻¹ = q⁻¹. That alone does not decide.</p>
          <p>
            {inside
              ? `But 1 goes to ${k}, in its own cycle. The points ${listed(roots)} stay, there are three exchanges, and t is odd. So this t does not lie in a simple group.`
              : `Here 1 goes to ${k}, in the other cycle. Nothing stays, there are four exchanges, and t is even. ${j ? `Together with q this gives also −1/z, as t q${j === 1 ? "" : "²"}.` : "This is −1/z itself."}`}
          </p>
        </div>
      </div>
    </>
  );
}

export default function EightPoints({ show = "own" }: { show?: "own" | "last" }) {
  return show === "own" ? <Own /> : <Last />;
}
