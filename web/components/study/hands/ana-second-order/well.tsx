"use client";

import { useRef, useState } from "react";
import { Grip } from "../kit";
import { clamp } from "../numbers";
import { Act, Said, round } from "../ana-shared/plot";
import { best, pulls, sum, total, type P } from "./ways";

const NAMES = ["A", "B", "C"];
const FIRST: P[] = [[1.2, 1.4], [6.6, 1.8], [3.2, 6.4]];
const S = 58;
const [X, Y] = [(x: number) => 10 + S * x, (y: number) => 460 - S * y];
const put = (v: number) => clamp(Math.round(v * 20) / 20, 0.3, 7.5);

/** Three villages and a well. Each village pulls with the same strength, and the sum of the pulls says where to go. */
export default function Well() {
  const [all, setAll] = useState<P[]>(FIRST);
  const [x, setX] = useState<P>([5.4, 5.2]);
  const svg = useRef<SVGSVGElement>(null);
  const each = pulls(x, all);
  const s = sum(each);
  const here = total(x, all);
  const goal = best(all);
  const more = here - total(goal, all);
  const village = all.findIndex((p) => p[0] === x[0] && p[1] === x[1]);
  const rest = Math.hypot(...s);
  const there = village >= 0 ? rest <= 1 : more < 1e-4;
  const move = (i: number) => (px: number, py: number) => setAll(all.map((p, j) => (j === i ? [put((px - 10) / S), put((460 - py) / S)] : p)));
  const push = (i: number) => (d: number, up: boolean) => setAll(all.map((p, j) => (j === i ? [put(p[0] + (up ? 0 : d * 0.05)), put(p[1] + (up ? d * 0.05 : 0))] : p)));
  return (
    <>
      <div className="duo">
        <svg ref={svg} viewBox="0 0 470 470" className="art art--square" role="group" aria-label="Three villages and a well">
          {all.map((p, i) => (
            <path key={i} className="rl-thin" d={`M${round(X(x[0]))} ${round(Y(x[1]))}L${round(X(p[0]))} ${round(Y(p[1]))}`} />
          ))}
          {each.map((u, i) => (
            <path key={i} className="rl-a" d={`M${round(X(x[0]))} ${round(Y(x[1]))}L${round(X(x[0] + u[0]))} ${round(Y(x[1] + u[1]))}`} />
          ))}
          <path className="rl-b" d={`M${round(X(x[0]))} ${round(Y(x[1]))}L${round(X(x[0] + s[0]))} ${round(Y(x[1] + s[1]))}`} />
          {all.map((p, i) => (
            <g key={i}>
              <Grip svg={svg} x={X(p[0])} y={Y(p[1])} now={p[0]} min={0.3} max={7.5} says={`${p[0]} to the right and ${p[1]} up`} kind="a" label={`The village ${NAMES[i]}`} move={move(i)} nudge={push(i)} />
              <text x={X(p[0])} y={Y(p[1]) + 32} textAnchor="middle">
                {NAMES[i]}
              </text>
            </g>
          ))}
          <Grip svg={svg} x={X(x[0])} y={Y(x[1])} now={x[0]} min={0.3} max={7.5} says={`${x[0].toFixed(2)} to the right and ${x[1].toFixed(2)} up`} kind="b" label="The well" move={(px, py) => setX([put((px - 10) / S), put((460 - py) / S)])} nudge={(d, up) => setX([put(x[0] + (up ? 0 : d * 0.05)), put(x[1] + (up ? d * 0.05 : 0))])} />
        </svg>
        <Said tall="13em">
          <p className="big">The three distances add up to {here.toFixed(3)}.</p>
          <p>{there ? "No place is better." : `The best place has ${more < 0.001 ? "less than 0.001" : more.toFixed(3)} less.`}</p>
          <p>
            {village >= 0
              ? `The well is in the village ${NAMES[village]}. The other two pull with ${rest.toFixed(2)} together. ${rest <= 1 ? "The village itself holds with up to 1, and this is enough." : "The village itself holds with 1 at most, and this is not enough."}`
              : `The three pulls together have the strength ${rest.toFixed(2)}.`}
          </p>
          <p className="hands__acts">
            <Act on={() => setX(goal)} off={there}>
              Show me the best place
            </Act>
            <Act
              on={() => {
                setAll(FIRST);
                setX([5.4, 5.2]);
              }}
            >
              Begin again
            </Act>
          </p>
        </Said>
      </div>
      <p className="lab">Pull the well, and the villages too. Each village pulls with the strength 1. The orange line is the sum of the pulls.</p>
    </>
  );
}
