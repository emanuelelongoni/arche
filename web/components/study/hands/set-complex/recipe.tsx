"use client";

import { useRef, useState } from "react";
import { Choose, Grip, Scrub } from "../kit";
import { clamp, dec } from "../numbers";
import { Said } from "../ana-complex/plane";
import { Arrow } from "./arrow";
import { lead, times, written, type Pair } from "./complex";
import "./complex.css";

const [W, H] = [620, 520];
const by = (t: number, [a, b]: Pair): Pair => [t * a, t * b];
const half = ([a, b]: Pair): Pair => [-b, a];
const plain = (v: number) => (Math.abs(v - Math.round(v)) < 1e-9 ? dec(v, 0) : dec(v, 1));
const say = ([a, b]: Pair) => (Number.isInteger(a) && Number.isInteger(b) ? written([a, b]) : `${plain(a)} ${b < 0 ? "−" : "+"} ${plain(Math.abs(b))}i`);

/** Where to go from 2 + i, and how large one step is drawn. Each address on the paper of 2 + i is a number of fifths. */
const FLAGS: { to: Pair; one: number }[] = [{ to: [0, 5], one: 40 }, { to: [-4, 3], one: 40 }, { to: [1, 0], one: 80 }];
const FROM: Pair = [2, 1];

/** The squared paper of an arrow: one step along is the arrow, one step up is the turned arrow. A product is an address on it, and to divide is to find the address of a flag. */
export default function Recipe() {
  const [task, choose] = useState(0);
  const [w5, setW] = useState<Pair>([5, 5]); // w in fifths, so that nothing is rounded
  const [own, setZ] = useState<Pair>([2, 1.5]);
  const svg = useRef<SVGSVGElement>(null);
  const flag = FLAGS[task];
  const [z, one] = flag ? [FROM, flag.one] : [own, 28];
  const at = ([x, y]: Pair): [number, number] => [W / 2 + x * one, H / 2 - y * one];
  const w: Pair = [w5[0] / 5, w5[1] / 5];
  const end = by(0.2, times(w5, z));
  const knee = by(w[0], z);
  const there = !!flag && lead(w5, FROM, flag.to);
  const put = (x: number, y: number) => {
    const q: Pair = [clamp(Math.round(x * 2) / 2, -2.5, 2.5), clamp(Math.round(y * 2) / 2, -2, 2)];
    if (q[0] !== own[0] || q[1] !== own[1]) setZ(q);
  };
  const begin = (i: number) => {
    choose(i);
    setW(FLAGS[i] ? [5, 5] : [5, 10]);
  };
  const line = (p: Pair, q: Pair) => `M${at(p).map((v) => v.toFixed(1)).join(" ")}L${at(q).map((v) => v.toFixed(1)).join(" ")}`;
  const many = z[0] || z[1] ? Math.ceil(16 / Math.hypot(...z)) : 0;
  const paper = Array.from({ length: many * 2 + 1 }, (_, i) => i - many).map((n) => {
    const [a, b] = [by(n, z), by(n, half(z))];
    const far = by(many, z);
    const up = by(many, half(z));
    const plus = (p: Pair, q: Pair, s: number): Pair => [p[0] + s * q[0], p[1] + s * q[1]];
    return line(plus(a, up, -1), plus(a, up, 1)) + line(plus(b, far, -1), plus(b, far, 1));
  });
  const scrub = (k: 0 | 1, label: string) => (
    <Scrub value={w5[k]} min={-10} max={10} step={flag ? 1 : 5} px={flag ? 9 : 24} show={(v) => plain(v / 5)} label={label} on={(v) => setW(k ? [w5[0], v] : [v, w5[1]])} />
  );
  const other = by(own[0], w); // the first piece of the way if z is the instruction
  return (
    <>
      <Choose names={[...FLAGS.map((f) => <>to {written(f.to)}</>), "two ways"]} at={task} on={begin} label="What to do" />
      <p>
        {flag ? (
          <>
            The tilted paper belongs to the arrow <i>z</i> = 2 + i. Reach the flag: take {scrub(0, "How many times the arrow")} times the arrow and {scrub(1, "How many times the turned arrow")} times the turned arrow.
          </>
        ) : (
          <>
            Pull the arrow <i>z</i>, and choose <i>w</i> = {scrub(0, "The real part of w")} + {scrub(1, "The imaginary part of w")}
            <i>i</i>. One way carries out <i>w</i> on <i>z</i>, the other one <i>z</i> on <i>w</i>.
          </>
        )}
      </p>
      <div className="duo">
        <svg ref={svg} viewBox={`0 0 ${W} ${H}`} className="art art--square cx-cut" role="group" aria-label="The squared paper of the arrow z, and the way to the product">
          {flag && <path className="cx-tilted" d={paper.join("")} />}
          <path className="cx-cross" d={`M0 ${H / 2}H${W}M${W / 2} 0V${H}`} />
          {!flag && (
            <>
              <Arrow from={at([0, 0])} to={at(w)} kind="thin" />
              <path className="cx-other" d={`${line([0, 0], other)}${line(other, end)}`} />
            </>
          )}
          {flag && <Arrow from={at([0, 0])} to={at(half(z))} kind="thin" />}
          {flag && <Arrow from={at([0, 0])} to={at(z)} kind="thin" />}
          <Arrow from={at(knee)} to={at(end)} kind="b" />
          <Arrow from={at([0, 0])} to={at(knee)} />
          {flag && <path className="cx-flag" d={`M${at(flag.to).join(" ")}v-40l26 10l-26 10`} />}
          <circle className="cx-end" cx={at(end)[0]} cy={at(end)[1]} r={8} />
          {!flag && (
            <text className="cx-name" x={clamp(at(end)[0] + (end[0] < 0 ? -26 : 26), 30, W - 30)} y={clamp(at(end)[1] + (end[1] < 0 ? 26 : -14), 24, H - 12)}>
              wz
            </text>
          )}
          {!flag && <Grip svg={svg} x={at(z)[0]} y={at(z)[1]} now={z[0]} min={-2.5} max={2.5} says={say(z)} kind="b" label="The end of the arrow z" move={(x, y) => put((x - W / 2) / one, (H / 2 - y) / one)} nudge={(d, up) => (up ? put(z[0], z[1] + d / 2) : put(z[0] + d / 2, z[1]))} />}
        </svg>
        <Said tall="13em">
          {flag ? (
            <>
              <p className="big">{there ? "You are there." : <>You are at {say(end)}.</>}</p>
              <p>
                ({say(w)}) · (2 + i) = {say(end)}
              </p>
              <p>
                {!there
                  ? `The flag stands at ${written(flag.to)}.${task === 2 ? " It is not on a crossing, so whole steps do not reach it." : ""}`
                  : task === 2
                    ? "This number undoes 2 + i. Look at its own direction: it points down as steeply as 2 + i points up."
                    : `So you have divided: ${written(flag.to)} by 2 + i is ${say(w)}.`}
              </p>
            </>
          ) : (
            <>
              <p className="big">
                <i>wz</i> = {say(end)}
              </p>
              <p>
                <i>w</i> says: {plain(w[0])} times <i>z</i>, and {plain(w[1])} times the turned <i>z</i>. This is the way in colour.
              </p>
              <p>
                <i>z</i> says: {plain(z[0])} times <i>w</i>, and {plain(z[1])} times the turned <i>w</i>. This is the way in grey. Try to make the two ends different.
              </p>
            </>
          )}
        </Said>
      </div>
    </>
  );
}
