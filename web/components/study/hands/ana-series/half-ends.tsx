"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { PIECES, blocks } from "./factorials";
import "./series.css";

const [L, B, S, H] = [80, 350, 800, 310];

/** The value at the left end up to c, the value at the right end from c on. Where should c be? */
export default function HalfEnds() {
  const [i, setI] = useState(0);
  const [h, set] = useState(30);
  const svg = useRef<SVGSVGElement>(null);
  const c = h / 100;
  const { f, area } = PIECES[i];
  const X = (x: number) => L + x * S;
  const Y = (y: number) => B - y * H;
  const put = (v: number) => set(clamp(Math.round(v), 0, 100));
  const curve = Array.from({ length: 101 }, (_, k) => `${X(k / 100)} ${Y(f(k / 100))}`).join("L");
  const off = blocks(f, c) - area;
  return (
    <>
      <p>Here the number <i>c</i> has a picture. The left end counts from 0 to <i>c</i>, and the right end from <i>c</i> to 1. Pull <i>c</i>, and compare the two blocks with the area under the curve.</p>
      <Choose names={PIECES.map((p) => p.name)} at={i} on={setI} label="The curve" />
      <svg ref={svg} viewBox="0 0 960 400" className="art" role="group" aria-label="Two blocks and a curve">
        <path className="column" d={`M${X(0)} ${B}V${Y(f(0))}H${X(c)}V${Y(f(1))}H${X(1)}V${B}Z`} />
        <path className="hop hop-a" d={`M${curve}`} />
        <path className="axis" d={`M${L - 20} ${B}H${L + S + 20}`} />
        <text x={X(0)} y={390} textAnchor="middle">0</text>
        <text x={X(1)} y={390} textAnchor="middle">1</text>
        <Grip svg={svg} x={X(c)} y={B} now={h} min={0} max={100} says={dec(c, 2)} kind="b" label="The place c" move={(x) => put(((x - L) / S) * 100)} nudge={(d) => put(h + d)} />
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "8em" } as React.CSSProperties}>
        <p>For <i>c</i> = {dec(c, 2)} the blocks have the area {dec(blocks(f, c), 3)}, and the curve has {dec(area, 3)}.</p>
        <p className="big">{Math.abs(off) < 1e-9 ? "Exactly right." : `The blocks have ${dec(Math.abs(off), 3)} too ${off > 0 ? "much" : "little"}.`}</p>
        <p>{i === 0 ? "On a straight line only one place is right. It would be the same place for every other line that is not level." : "For a bent curve the best place lies elsewhere, and each curve has its own. But on a short piece every smooth curve is almost straight."}</p>
      </div>
    </>
  );
}
