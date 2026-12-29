"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { Said, graph, round } from "../ana-shared/plot";
import { down, land, summit } from "./ways";

const Y = (v: number) => 250 - 68 * v;

/** The heights along a way out of the hollow that first follows the line x = 1 and then turns. */
export default function Escape() {
  const [y, setY] = useState(1);
  const [u, top] = summit(y);
  const end = down(y);
  const last = (x: number) => 560 + (320 * x) / (end * 1.06);
  return (
    <>
      <p>
        Walk from the hollow to (1, 0), then along the line x = 1 as far as y = <Scrub value={y} min={1} max={100} px={5} label="How far you walk along the line" on={setY} />, and only then turn towards larger x.
      </p>
      <svg viewBox="0 0 960 320" className="art" role="img" aria-label={`The heights along the way. The highest is ${top.toFixed(3)}`}>
        <path className="axis" d={`M60 ${Y(0)}H900`} />
        <path className="rl-dash" d={`M60 ${Y(1)}H900`} />
        <path className="rl-a" d={graph((x) => land(x, 0), (x) => 60 + 240 * x, Y, 0, 1)} />
        <path className="rl-a" d={`M300 ${Y(1)}H560`} />
        <path className="rl-a" d={graph((x) => land(1 + x, y), last, Y, 0, end * 1.06)} />
        <circle className="rl-dot--b" cx={60} cy={Y(0)} r={7} />
        <circle className="rl-dot--b" cx={round(last(u))} cy={round(Y(top))} r={6} />
      </svg>
      <Said tall="6em">
        <p className="big">The highest place on your way: {top.toFixed(top < 1.1 ? 4 : 2)}.</p>
        <p>
          You reach it at x = {(1 + u).toFixed(3)}. From x = {(1 + end).toFixed(3)} on you are lower than in the hollow. {y < 100 ? "Walk farther, and you climb less." : "Farther out there are still better ways. None of them stays at 1."}
        </p>
      </Said>
      <p className="lab">The heights along the way, from the hollow on the left. The dashed line is the height 1. The middle part is as long as y, and it is drawn at a fixed length.</p>
    </>
  );
}
