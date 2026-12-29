"use client";

import { useRef, useState } from "react";
import { Choose } from "../kit";
import { dec } from "../numbers";
import { One, Pull, Say, back, graph, scale } from "../ana-ends/draw";
import { apart, at, bell, heat, total } from "./heat";

const GIVEN = [
  { name: "a lopsided start", lumps: [2, 0, 0.5, 0, 1] },
  { name: "one piece, off the middle", lumps: [0, 0, 0, 0, 1.5] },
  { name: "as much cold as heat", lumps: [0, 1, 0, -1, 0] },
];
const S = scale(-3, 3, 30, 570);
const H = scale(-1, 2, 130, 20);


/** Two digits that count, however small the number is. */
const small = (v: number) => dec(v, v > 0 && v < 0.1 ? 1 - Math.floor(Math.log10(v)) : 2);

/** Heat that starts in five points, against one bell with the same total. */
export default function OwnLumps() {
  const [lumps, put] = useState(GIVEN[0].lumps);
  const [k, set] = useState(-0.7);
  const svg = useRef<SVGSVGElement>(null);
  const t = 10 ** k;
  const m = total(lumps);
  const none = Math.abs(m) < 1e-9;
  const wide = 3 + 4 * Math.sqrt(t);
  const X = scale(-wide, wide, 30, 570);
  const [f, g] = [(x: number) => heat(lumps, x, t), (x: number) => m * bell(t, x)];
  const seen = Array.from({ length: 401 }, (_, i) => -wide + (wide * i) / 200);
  const all = [0, ...seen.map(f), ...(none ? [] : seen.map(g))];
  const [low, high] = [Math.min(...all), Math.max(...all)];
  const Y = high - low > 1e-12 ? scale(low, high, 316, 176) : () => 246;
  const off = none ? 0 : (apart(lumps, t) / Math.abs(m * bell(t, 0))) * 100;
  return (
    <>
      <p>Put heat into five points of a rod, or cold, which is less than nothing. Then wait.</p>
      <Choose names={GIVEN.map((s) => s.name)} at={GIVEN.findIndex((s) => s.lumps.join() === lumps.join())} on={(i) => put(GIVEN[i].lumps)} label="A start to begin with" />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 600 330" className="art" role="group" aria-label={`The rod after the time ${dec(t)}`}>
          <path className="axis" d={`M30 ${H(0).toFixed(1)}H570`} />
          {lumps.map((v, i) => (
            <g key={i}>
              <path className={v < 0 ? "pl-b" : "pl-a"} d={`M${S(at(i, lumps)).toFixed(1)} ${H(0).toFixed(1)}V${H(v).toFixed(1)}`} />
              <One svg={svg} along="y" x={S(at(i, lumps))} y={H(v)} v={v} lo={-1} hi={2} step={0.25} to={back(-1, 2, 130, 20)} kind="a" label={`The heat put in at ${dec(at(i, lumps), 0)}`} on={(to) => put(lumps.map((l, j) => (j === i ? to : l)))} />
            </g>
          ))}
          <path className="axis" d={`M30 ${Y(0).toFixed(1)}H570`} />
          {!none && <path className="pl-b" strokeDasharray="8 8" d={graph(g, -wide, wide, X, Y, 240)} />}
          <path className="pl-a" d={graph(f, -wide, wide, X, Y, 240)} />
        </svg>
        <Say tall="14em">
          <p className="big">{none ? "Your amounts add up to 0." : `Off by ${dec(off, off < 10 ? 1 : 0)} per cent of the peak.`}</p>
          <p>
            {none
              ? `So there is no bell to compare with. All that is left is a memory of where the heat and the cold were. The highest temperature is now ${small(high)}.`
              : `Your total is ${dec(m)}. The broken line is one bell with this total, started at 0. The two differ most by ${small(apart(lumps, t))}.`}
          </p>
          <p>
            The lower picture shows the rod from −{dec(wide, 1)} to {dec(wide, 1)}, enlarged upwards.
          </p>
        </Say>
      </div>
      <Pull name="The time, as a power of ten" says={`time ${dec(t, t < 10 ? 2 : 0)}`} value={k} min={-1.5} max={3} step={0.05} on={set} />
    </>
  );
}
