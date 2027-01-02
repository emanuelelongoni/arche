"use client";

import type { RefObject } from "react";
import { Choose, kept } from "../kit";
import { Hold, through, Ways } from "./plane";
import type { Point } from "./loops";

type Six = Point[];
export const WAYS: { name: string; w: Six }[] = [
  { name: "round the point", w: [[2.5, -1], [2, 1.5], [-0.5, 2.5], [-2.5, 1], [-2, -1.5], [0.5, -2]] },
  { name: "beside it", w: [[3, -1], [3, 1], [2, 2], [1, 1], [1, -1], [2, -2]] },
  { name: "a figure of eight", w: [[-2.5, 1.5], [-2.5, -1.5], [-1, -1.5], [2, 1.5], [3.5, 1.5], [3.5, -1.5]] },
  { name: "twice round", w: [[2.5, -1.5], [0, 2.5], [-2.5, -1.5], [1.5, -1], [-0.5, 1.5], [-1.5, -1]] },
];
export const ways = (first: number) => kept({ w: WAYS[first].w, ray: 24, a: [3, 2] as Point });

export const Begin = ({ w, set }: { w: Six; set: (w: Six) => void }) => <Choose names={WAYS.map((o) => o.name)} at={WAYS.findIndex((o) => o.w.every((p, i) => p[0] === w[i][0] && p[1] === w[i][1]))} on={(i) => set(WAYS[i].w)} label="A way to begin with" />;
export const Line = ({ w }: { w: Six }) => (
  <>
    <path className="pl-way" d={`${through(w)}Z`} />
    <Ways w={w} />
  </>
);
export const Corners = ({ svg, w, set }: { svg: RefObject<SVGSVGElement | null>; w: Six; set: (w: Six) => void }) => (
  <>
    {w.map((p, i) => (
      <Hold key={i} svg={svg} p={p} set={(q) => set(w.map((o, j) => (j === i ? q : o)))} label={`Corner ${i + 1}`} />
    ))}
  </>
);
