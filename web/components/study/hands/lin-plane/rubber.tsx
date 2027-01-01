"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp } from "../numbers";
import { round, Said } from "../ana-shared/plot";
import { Arrow } from "../set-complex/arrow";
import "../set-complex/complex.css";
import { apply, F, factor, same, type Point, type Table } from "./plane";
import { Entries, plain } from "./table";

const [W, H, UNIT] = [620, 540, 30];
const at = ([x, y]: Point): [number, number] => [round(W / 2 + x * UNIT), round(H / 2 + 20 - y * UNIT)];
const way = (ps: Point[]) => "M" + ps.map((p) => at(p).join(" ")).join("L");
const RANGE = Array.from({ length: 25 }, (_, i) => i - 12);
const SOME: [string, Table][] = [
  ["the sheet", [2, -1, 1, 1]],
  ["a turn", [0, -1, 1, 0]],
  ["a mirror", [-1, 0, 0, 1]],
  ["a slide", [1, 1, 0, 1]],
  ["pressed flat", [2, 1, 1, 0.5]],
];

/** The reader pulls the images of (1, 0) and (0, 1); the grid and the letter follow. */
export default function Rubber() {
  const [t, pull] = useState<Table>(SOME[0][1]);
  const svg = useRef<SVGSVGElement>(null);
  const [a, b, c, d] = t;
  const k = factor(t);
  const snap = (x: number, y: number): Point => [clamp(Math.round(x * 2) / 2, -2, 2), clamp(Math.round(y * 2) / 2, -2, 2)];
  const first = (x: number, y: number) => {
    const [u, v] = snap(x, y);
    if (u !== a || v !== c) pull([u, b, v, d]);
  };
  const second = (x: number, y: number) => {
    const [u, v] = snap(x, y);
    if (u !== b || v !== d) pull([a, u, c, v]);
  };
  const real = (f: (x: number, y: number) => void) => (x: number, y: number) => f((x - W / 2) / UNIT, (H / 2 + 20 - y) / UNIT);
  const lines = RANGE.map((n) => way([apply(t, [n, -12]), apply(t, [n, 12])]) + way([apply(t, [-12, n]), apply(t, [12, n])])).join("");
  const tip = apply(t, [2, 3]);
  const still = same(t, [1, 0, 0, 1]);
  return (
    <>
      <p>Pull the two rings. They are the places where the arrows (1, 0) and (0, 1) go, and the letter must follow.</p>
      <Choose names={SOME.map((s) => s[0])} at={SOME.findIndex((s) => same(s[1], t))} on={(i) => pull(SOME[i][1])} label="Some tables" />
      <div className="duo">
        <svg ref={svg} viewBox={`0 0 ${W} ${H}`} className="art art--square ln-clip" role="group" aria-label="The sheet of rubber with the letter F, before and after">
          <path className="ln-grid" d={RANGE.map((n) => `M${at([n, 0])[0]} 0V${H}M0 ${at([0, n])[1]}H${W}`).join("")} />
          <path className="ln-new" d={lines} />
          <path className="ln-cell" d={way([[0, 0], [a, c], [a + b, c + d], [b, d]]) + "Z"} />
          {!still && <path className="ln-letter ln-letter--old" d={F.map(way).join("")} />}
          <path className="ln-letter" d={F.map((s) => way(s.map((p) => apply(t, p)))).join("")} />
          <Arrow from={at([0, 0])} to={at([a, c])} short={9} />
          <Arrow from={at([0, 0])} to={at([b, d])} kind="b" short={9} />
          <Grip svg={svg} x={at([b, d])[0]} y={at([b, d])[1]} now={b} min={-2} max={2} says={`${plain(b)}, ${plain(d)}`} kind="b" label="Where (0, 1) goes" move={real(second)} nudge={(s, up) => (up ? second(b, d + s / 2) : second(b + s / 2, d))} />
          <Grip svg={svg} x={at([a, c])[0]} y={at([a, c])[1]} now={a} min={-2} max={2} says={`${plain(a)}, ${plain(c)}`} kind="a" label="Where (1, 0) goes" move={real(first)} nudge={(s, up) => (up ? first(a, c + s / 2) : first(a + s / 2, c))} />
        </svg>
        <Said tall="15em">
          <p>
            <Entries t={t} name="The table" />
          </p>
          <p className="big">{k ? `All areas times ${plain(Math.abs(k))}.` : "Pressed flat."}</p>
          <p>
            The tip of the F was at (2, 3). Now it is at 2 · ({plain(a)}, {plain(c)}) + 3 · ({plain(b)}, {plain(d)}) = ({plain(tip[0])}, {plain(tip[1])}).
          </p>
          <p>
            {still
              ? "This is the table that does nothing."
              : !k
                ? "The whole plane lies on one line now, or on one point. Nobody can find the letter again."
                : k < 0
                  ? "The sheet was turned over: one sees the F from behind."
                  : "The sheet still lies on its back. However the F was bent and turned, it is not a mirror image."}
          </p>
        </Said>
      </div>
    </>
  );
}
