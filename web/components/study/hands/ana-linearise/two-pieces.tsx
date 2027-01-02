"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { Axes, Board, plane } from "../ana-plane/parts";
import type { Pair } from "../ana-plane/two";

/** Pieces of the line with an antiderivative on each, and the places where the reader takes hold of the curves. */
const SHAPES: { name: string; f: (x: number) => number; pieces: Pair[]; holds: Pair }[] = [
  { name: "the slope 1/x, without 0", f: (x) => Math.log(Math.abs(x)), pieces: [[-3, -0.02], [0.02, 3]], holds: [-1, 1] },
  { name: "the slope x/2, everywhere", f: (x) => (x * x) / 4, pieces: [[-3, 3]], holds: [-1, 1] },
  { name: "the slope 0, without 0", f: () => 0, pieces: [[-3, -0.02], [0.02, 3]], holds: [-1, 1] },
];
const p = plane(230, 200, 72);
const [LEFT, RIGHT] = [-2, 2];
const curve = (f: (x: number) => number, [a, b]: Pair, c: number) => p.path(Array.from({ length: 81 }, (_, i): Pair => { const x = a + ((b - a) * i) / 80; return [x, f(x) + c]; }));

/** The reader shifts an antiderivative, piece by piece where there are pieces. */
export default function TwoPieces() {
  const [{ s, c }, set] = useState({ s: 0, c: [0, 0] as Pair });
  const box = useRef<SVGSVGElement>(null);
  const { f, pieces, holds } = SHAPES[s];
  const one = pieces.length === 1;
  const put = (i: number, y: number) => {
    const v = clamp(Math.round((y - f(holds[i])) * 4) / 4, -2, 2);
    set((o) => ({ ...o, c: one ? [v, v] : (o.c.map((x, j) => (j === i ? v : x)) as Pair) }));
  };
  const at = (x: number) => f(x) + c[x < 0 ? 0 : 1];
  const climbs: [string, number][] = [
    [`from −2 to −1`, at(-1) - at(LEFT)],
    [`from 1 to 2`, at(RIGHT) - at(1)],
    [`from −1 to 1`, at(1) - at(-1)],
  ];
  return (
    <>
      <p>Each curve has the slope that is prescribed. Take hold of a point, and push the curve up or down.</p>
      <Choose names={SHAPES.map((x) => x.name)} at={s} on={(i) => set((o) => ({ s: i, c: SHAPES[i].pieces.length === 1 ? [o.c[0], o.c[0]] : o.c }))} label="The slope" />
      <div className="duo">
        <Board box={box} label="An antiderivative, with a point on each side of 0 to take hold of" over={holds.map((x, i) => {
          const [px, py] = p.at([x, at(x)]);
          return <Grip key={i} svg={box} x={px} y={py} now={c[i]} min={-2} max={2} kind={i ? "a" : "b"} label={`The curve at ${x < 0 ? "−1" : "1"}`} move={(a, b) => put(i, p.back(a, b)[1])} nudge={(d) => put(i, at(x) + d / 4)} />;
        })}>
          <Axes p={p} />
          {pieces.map((q, i) => (
            <path key={i} className={`pl-line pl-line--${one || i ? "a" : "b"}`} d={curve(f, q, c[i])} />
          ))}
        </Board>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
          <table className="pl-table">
            <thead>
              <tr>
                <th>The climb</th>
                <th>is</th>
              </tr>
            </thead>
            <tbody>
              {climbs.map(([name, v]) => (
                <tr key={name}>
                  <td>{name}</td>
                  <td>{dec(v)}</td>
                </tr>
              ))}
            </tbody>
          </table>
          <p className="big">{one ? "One piece, one constant." : c[0] === c[1] ? "The same constant on both pieces." : "Two pieces, two constants."}</p>
          <p>{one ? "Whichever point you hold, the whole curve goes with it. No climb ever changes." : "The first two climbs never change, whatever you do. The third one is whatever you like, for no road in the set leads from −1 to 1."}</p>
        </div>
      </div>
    </>
  );
}
