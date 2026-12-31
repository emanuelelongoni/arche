"use client";

import { useRef, useState } from "react";
import { Choose, Grip, Scrub } from "../kit";
import { clamp, dec } from "../numbers";
import { Said } from "../ana-complex/plane";
import { Arrow } from "./arrow";
import { times, written, type Pair } from "./complex";
import "./complex.css";

const [W, H, ONE] = [620, 520, 26];
const at = ([x, y]: Pair): [number, number] => [W / 2 + x * ONE, H / 2 - y * ONE];
const by = (t: number, [a, b]: Pair): Pair => [t * a, t * b];
const half = ([a, b]: Pair): Pair => [-b, a];
/** Halves are written with a point, whole numbers without. */
const plain = (v: number) => (Number.isInteger(v) ? dec(v, 0) : dec(v, 1));
const say = ([a, b]: Pair) => (Number.isInteger(a) && Number.isInteger(b) ? written([a, b]) : `${plain(a)} ${b < 0 ? "−" : "+"} ${plain(Math.abs(b))}i`);

/** "a times the arrow, and b times the turned arrow", drawn for the reader's arrow, and the other way round as well. */
export default function Recipe() {
  const [w, setW] = useState<Pair>([2, 1]);
  const [z, setZ] = useState<Pair>([2, 1.5]);
  const [who, turn] = useState(0);
  const svg = useRef<SVGSVGElement>(null);
  const [r, v] = who ? [z, w] : [w, z]; // r is the recipe and v the arrow it is carried out on
  const end = times(w, z);
  const knee = by(r[0], v);
  const put = (x: number, y: number) => {
    const q: Pair = [clamp(Math.round(x * 2) / 2, -2.5, 2.5), clamp(Math.round(y * 2) / 2, -2, 2)];
    if (q[0] !== z[0] || q[1] !== z[1]) setZ(q);
  };
  const names: [string, string] = who ? ["w", "z"] : ["z", "w"];
  const zero = !v[0] && !v[1];
  return (
    <>
      <p>
        Pull the ring at the end of the arrow <i>z</i>, and choose the number <i>w</i> = <Scrub value={w[0]} min={-3} max={3} px={18} label="The real part of w" on={(a) => setW([a, w[1]])} /> + <Scrub value={w[1]} min={-3} max={3} px={18} label="The imaginary part of w" on={(b) => setW([w[0], b])} />
        <i>i</i>.
      </p>
      <Choose names={["w acts on z", "z acts on w"]} at={who} on={turn} label="Which number is the instruction" />
      <div className="duo">
        <svg ref={svg} viewBox={`0 0 ${W} ${H}`} className="art art--square" role="group" aria-label="The arrow, the turned arrow and the product">
          <path className="cx-paper" d={Array.from({ length: 23 }, (_, i) => `M${at([i - 11, 0])[0]} 0V${H}`).join("") + Array.from({ length: 19 }, (_, i) => `M0 ${at([0, i - 9])[1]}H${W}`).join("")} />
          <path className="cx-cross" d={`M0 ${H / 2}H${W}M${W / 2} 0V${H}`} />
          <Arrow from={at(knee)} to={at(end)} kind="b" />
          <Arrow from={at([0, 0])} to={at(knee)} />
          <Arrow from={at([0, 0])} to={at(z)} kind="thin" short={9} />
          {who === 1 && <Arrow from={at([0, 0])} to={at(w)} kind="thin" />}
          <circle className="cx-end" cx={at(end)[0]} cy={at(end)[1]} r={8} />
          <text className="cx-name" x={clamp(at(end)[0] + (end[0] < 0 ? -26 : 26), 30, W - 30)} y={clamp(at(end)[1] + (end[1] < 0 ? 26 : -14), 24, H - 12)}>
            wz
          </text>
          <Grip svg={svg} x={at(z)[0]} y={at(z)[1]} now={z[0]} min={-2.5} max={2.5} says={say(z)} kind="b" label="The end of the arrow z" move={(x, y) => put((x - W / 2) / ONE, (H / 2 - y) / ONE)} nudge={(d, up) => (up ? put(z[0], z[1] + d / 2) : put(z[0] + d / 2, z[1]))} />
        </svg>
        <Said tall="13em">
          <p className="big">
            <i>wz</i> = {say(end)}
          </p>
          <p>
            Take {plain(r[0])} times the arrow <i>{names[0]}</i>, that is {say(knee)}. Add {plain(r[1])} times the turned arrow, that is {say(by(r[1], half(v)))}.
          </p>
          <p>
            {zero || (!r[0] && !r[1])
              ? "One of the two numbers is 0, and so is the product."
              : !r[1]
                ? "This instruction has no part that turns. It stretches the arrow, and a negative number reverses it."
                : !r[0]
                  ? "Only the turned arrow is used. The product stands at a right angle to the arrow."
                  : who
                    ? "The two pieces of the way are others than before. The end is the same."
                    : "Now let z act on w. The way will be another one."}
          </p>
        </Said>
      </div>
    </>
  );
}
