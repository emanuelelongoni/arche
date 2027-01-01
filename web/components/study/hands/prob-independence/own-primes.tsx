"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { dec } from "../numbers";
import { about, Say } from "../prob-shared/parts";
import { depth, early, made, room } from "./primes";
import "../prob-chance/chance.css";
import "./independence.css";

const LISTS = [10, 1000, 1000000].map((n) => ({ n, points: made(n) }));
const word = (n: number) => String(n).replace(/\B(?=(\d{3})+$)/g, " ");
const [X0, Y0, W, H] = [30, 18, 280, 196];

/** The reader says how likely 2 and 3 are as divisors. Every choice is a draw in which they ignore each other, but small numbers come first only if the 3 obeys the 2. */
export default function OwnPrimes() {
  const [two, putTwo] = useState(250);
  const [three, putThree] = useState(200);
  const [at, upTo] = useState(0);
  const { n: N, points } = LISTS[at];
  const [x, y] = [two / 1000, three / 1000];
  const bad = early(points, x, y);
  const out = new Set(bad.map((b) => b.n));
  const [least, most] = room(points, x);
  const far = Math.log2(N);
  const deep = Math.max(...points.map((p) => depth(p, x, y)));
  const place = (p: (typeof points)[number]) => [X0 + (W * Math.log2(p.n)) / far, Y0 + (0.94 * H * depth(p, x, y)) / deep];
  return (
    <>
      <p>
        In my draw 2 divides the number with the chance <Scrub value={two} min={50} max={900} px={3} label="The chance of 2" show={(v) => dec(v / 1000, 3)} on={putTwo} />, and 3 with the chance <Scrub value={three} min={5} max={900} px={3} label="The chance of 3" show={(v) => dec(v / 1000, 3)} on={putThree} />.
      </p>
      <Choose names={LISTS.map((l) => `up to ${word(l.n)}`)} at={at} on={upTo} label="Which numbers to look at" />
      <div className="duo">
        <svg viewBox="0 0 330 240" className="art" role="img" aria-label={`The numbers made of 2 and 3, up to ${N}, larger ones further to the right and less likely ones further down. ${bad.length} of them are more likely than a smaller one.`}>
          <path className="pc-floor" d={`M${X0} ${Y0 - 8}V${Y0 + H + 8}H${X0 + W + 8}`} />
          {points.map((p) => {
            const [u, v] = place(p);
            return (
              <g key={p.n}>
                <circle className={out.has(p.n) ? "pi-early" : "pc-dot"} cx={u} cy={v} r={at === 2 ? 3 : at ? 3.8 : 5} />
                {!at && <text className="pc-tick" x={u + (p.n === 1 ? 13 : out.has(p.n) ? 0 : -11)} y={v + (p.n === 1 ? 4 : out.has(p.n) ? -10 : 14)}>{p.n}</text>}
              </g>
            );
          })}
          <text className="pc-tick" x={X0 + W / 2} y={237}>larger numbers →</text>
          <text className="pc-tick" x={12} y={Y0 + H / 2} transform={`rotate(-90 12 ${Y0 + H / 2})`}>← less likely</text>
        </svg>
        <Say tall={13} narrow={20}>
          <p className="big">{bad.length ? `${word(bad[0].n)} is more likely than ${word(bad[0].than)}.` : "Small numbers come first."}</p>
          <p>{bad.length ? "The 2 and the 3 ignore each other, but the order is wrong." : `So it is for all numbers made of 2 and 3, up to ${word(N)}.`}</p>
          <p>
            Only numbers made of 2 and 3 are shown, and equal steps are equal factors. Up to here the 3 has room from {about(least, 4)} to {about(most, 4)}.
          </p>
        </Say>
      </div>
    </>
  );
}
