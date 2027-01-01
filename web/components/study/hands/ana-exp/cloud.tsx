"use client";

import { useRef, useState } from "react";
import { Grip, Scrub } from "../kit";
import { clamp, dec } from "../numbers";
import { graph, round, Said } from "../ana-shared/plot";
import { cloud, retreat, short, type Point } from "./growing";
import "./growing.css";

const [W, H, X0, Y0, SX, SY] = [560, 430, 50, 390, 160, 41];
const X = (x: number) => round(X0 + x * SX);
const Y = (y: number) => round(Y0 - y * SY);
const TOP = 9.2;
const MOST = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 20, 50]; // from 9 on only the claim 2.665 survives, and at 50 it falls too
const BEST = 2.665;
const seen = ([, y]: Point) => y <= TOP;

/** The reader claims an area after √2 days. The rule allows every claim, and the dots show what each one costs. */
export default function Cloud() {
  const [b, claim] = useState(3);
  const [at, more] = useState(2);
  const N = MOST[at];
  const svg = useRef<SVGSVGElement>(null);
  const dots = cloud(b, N);
  const back = retreat(dots.filter(seen)) ?? retreat(dots);
  const best = Math.abs(b - BEST) < 1e-6;
  const open = best && N >= 9; // the line 2^x gives the answer away, so it waits for it
  const fine = back && short(back[0][1], 3) === short(back[1][1], 3) ? 4 : 3;
  const area = (v: number) => (v < 0.0005 ? "less than 0.001" : `only ${short(v, fine)}`);
  const put = (v: number) => {
    const n = clamp(Math.round(v * 200) / 200, 1, 5);
    if (n !== b) claim(n);
  };
  return (
    <>
      <p>
        After √2 days they cover <Scrub value={b} min={1} max={5} step={0.005} px={5} label="Your claim for the area after √2 days" show={(v) => dec(v, 3)} on={put} /> m², you say. Steps of one day and of √2 days, forwards and backwards, lead to the times <i>m</i> + <i>n</i>√2 with whole numbers <i>m</i> and <i>n</i>. So the rule settles the area there. Here are those with <i>n</i> from −{N} to{" "}
        <Scrub value={at} min={0} max={MOST.length - 1} px={18} label="The largest n" show={(v) => String(MOST[v])} on={more} />. Find a claim with which the lilies never retreat, and then take more dots.
      </p>
      <div className="duo">
        <svg ref={svg} viewBox={`0 0 ${W} ${H}`} className="art art--square" role="group" aria-label="The areas that your claim settles, over the days from 0 to 3">
          <path className="axis" d={`M${X(0)} ${Y(0)}H${X(3.1)}M${X(0)} ${Y(0)}V${Y(TOP)}`} />
          <path className="rl-thin" d={`M${X(Math.SQRT2)} ${Y(0)}V${Y(TOP)}`} />
          {open && <path className="gr-faint" d={graph((u) => 2 ** u, X, Y, 0, 3, 80)} />}
          {dots.filter(seen).map(([x, y]) => (
            <circle key={x} className="rl-dot" cx={X(x)} cy={Y(y)} r={N > 12 ? 2.5 : 4} />
          ))}
          {back && seen(back[0]) && (
            <>
              <path className="rl-b" d={`M${X(back[0][0])} ${Y(back[0][1])}L${X(back[1][0])} ${Y(back[1][1])}`} />
              {back.map(([x, y]) => (
                <circle key={x} className="rl-dot--b" cx={X(x)} cy={Y(y)} r={5.5} />
              ))}
            </>
          )}
          {[0, 1, 2, 3].map((i) => (
            <text key={i} x={X(i)} y={Y(0) + 28}>
              {i}
            </text>
          ))}
          <text x={X(Math.SQRT2)} y={Y(0) + 28}>
            √2
          </text>
          {[1, 2, 4, 6, 8].map((i) => (
            <text key={i} className="rl-right" x={X(0) - 12} y={Y(i) + 6}>
              {i}
            </text>
          ))}
          <Grip svg={svg} x={X(Math.SQRT2)} y={Y(b)} now={b} min={1} max={5} says={`${dec(b, 3)} square metres after root 2 days`} kind="b" label="Your claim" move={(_, v) => put((Y0 - v) / SY)} nudge={(d) => put(b + d * 0.005)} />
        </svg>
        <Said tall="13em">
          <p className="big">{back ? "The lilies retreat." : "They never retreat, as far as these dots can tell."}</p>
          <p>
            {back
              ? back[0][1] < 0.0005
                ? `After ${short(back[0][0], 3)} days they cover less than 0.001 m², and after ${short(back[1][0], 3)} days still less.`
                : `After ${short(back[0][0], 3)} days they cover ${short(back[0][1], fine)} m², and after ${short(back[1][0], 3)} days ${area(back[1][1])} m².`
              : !open
                ? "No dot has caught your claim yet. Take more of them."
                : `You have ${BEST}, and every other claim in steps of 0.005 has fallen. Is it the number itself? Go on to n = 50.`}
          </p>
          <p>
            {open
              ? back
                ? "So even this claim is not exact. The number begins with 2.6651, and only for the number itself do all dots lie on the thin line 2ˣ."
                : "The thin line is 2ˣ. The dots lie so near to it that the eye sees no difference."
              : "The rule itself has no objection to any claim."}
          </p>
        </Said>
      </div>
    </>
  );
}
