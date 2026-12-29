"use client";

import { useRef, useState } from "react";
import { Grip } from "../kit";
import { clamp } from "../numbers";
import { Said, round } from "../ana-shared/plot";
import { meadow } from "./climbs";

const [OX, OY, ONE] = [40, 420, 105];
const X = (x: number) => OX + ONE * x;
const Y = (y: number) => OY - ONE * y;
const TREE: [number, number] = [3, 2];
const show = (v: number) => (Math.round(v * 100) / 100).toString();

/** Two fences that can be moved, a tree, and the nearest point that is allowed. */
export default function Fences() {
  const [p, setP] = useState(2);
  const [q, setQ] = useState(3);
  const svg = useRef<SVGSVGElement>(null);
  const { at, prices, least } = meadow(TREE, p, q);
  const snap = (v: number) => clamp(Math.round(v * 20) / 20, 0.5, 3.75);
  const held = prices.filter((v) => v > 0).length;
  return (
    <>
      <div className="duo">
        <svg ref={svg} viewBox="0 0 470 470" className="art art--square" role="group" aria-label="A meadow with a fence on the right and one above, and a tree">
          <rect className="rl-wash" x={X(0)} y={Y(q)} width={ONE * p} height={ONE * q} />
          <clipPath id="ip-meadow">
            <rect x={0} y={0} width={470} height={470} />
          </clipPath>
          <g clipPath="url(#ip-meadow)">
            {[0.5, 1, 1.5, 2].map((r) => (
              <circle key={r} className="rl-thin" cx={X(TREE[0])} cy={Y(TREE[1])} r={ONE * r} />
            ))}
            {held > 0 && <circle className="rl-dash" cx={X(TREE[0])} cy={Y(TREE[1])} r={round(ONE * Math.sqrt(least))} />}
          </g>
          <path className="rl-b" d={`M${X(p)} ${Y(0)}V${Y(4)}`} />
          <path className="rl-b" d={`M${X(0)} ${Y(q)}H${X(4)}`} />
          <circle className="rl-open" cx={X(TREE[0])} cy={Y(TREE[1])} r={8} />
          <circle className="rl-dot" cx={round(X(at[0]))} cy={round(Y(at[1]))} r={8} />
          <Grip svg={svg} x={X(p)} y={Y(0.35)} now={p} min={0.5} max={3.75} kind="b" label="The fence on the right" move={(x) => setP(snap((x - OX) / ONE))} nudge={(d) => setP(snap(p + d * 0.05))} />
          <Grip svg={svg} x={X(0.35)} y={Y(q)} now={q} min={0.5} max={3.75} kind="b" label="The fence above" move={(_, y) => setQ(snap((OY - y) / ONE))} nudge={(d) => setQ(snap(q + d * 0.05))} />
        </svg>
        <Said tall="14em">
          <p className="big">
            Price of the right fence: {show(prices[0])}. Price of the upper fence: {show(prices[1])}.
          </p>
          <p>{held === 0 ? "You are at the tree. No fence holds you back." : held === 1 ? (at[0] === p && at[1] === q ? "You stand at both fences, but only one holds you back. The price of the other is 0." : "You stand at one fence. The other one could be moved a little, and nothing would change.") : "You stand in the corner, and both fences hold you back."}</p>
          <p>
            The square of the distance to the tree is {show(least)}.{" "}
            {held > 0 && "Move a fence outwards by a hundredth, and it sinks by about a hundredth of the price."}
          </p>
        </Said>
      </div>
      <p className="lab">Pull the two fences. The ring is the tree, at 3 to the right and 2 up. The dot is the nearest place in the meadow.</p>
    </>
  );
}
