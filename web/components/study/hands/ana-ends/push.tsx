"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { Said, graph, round } from "../ana-shared/plot";
import { ROPES, gives } from "./ends";

const X = (x: number) => 30 + 410 * x;
const place = (k: number) => `${k}/28`;

/** Push at one place and measure at another, and then the other way round. */
export default function Push() {
  const [rope, setRope] = useState(0);
  const [a, setA] = useState(4);
  const [b, setB] = useState(12);
  const top = rope ? 0.27 : 0.55;
  const panel = (from: number, to: number, base: number) => {
    const [s, x] = [from / 28, to / 28];
    const Y = (u: number) => base - (125 * u) / top;
    return (
      <g key={base}>
        <path className="axis" d={`M${X(0)} ${base}H${X(1)}`} />
        <path className="rl-a" fill="none" d={graph((t) => gives(rope, t, s), X, Y, 0, 1, 168)} />
        <path className="rl-dash" d={`M${round(X(x))} ${base}V${round(Y(gives(rope, x, s)))}`} />
        <path className="rl-b" fill="none" d={`M${round(X(s))} ${base + 24}V${base + 5}m-5 8l5 -8l5 8`} />
        <circle className="rl-dot" cx={round(X(x))} cy={round(Y(gives(rope, x, s)))} r={5} />
        <circle className="rl-dot" cx={X(0)} cy={base} r={4} />
        <circle className="rl-dot" cx={X(1)} cy={base} r={4} />
      </g>
    );
  };
  const value = gives(rope, a / 28, b / 28);
  return (
    <>
      <Choose names={ROPES.map((r) => r.name)} at={rope} on={setRope} label="The rope" />
      <div className="duo">
        <svg viewBox="0 0 470 370" className="art" role="img" aria-label={`Above, a push at ${place(a)} and a mark at ${place(b)}. Below, the two places are exchanged.`}>
          {panel(a, b, 155)}
          {panel(b, a, 335)}
        </svg>
        <Said tall="13em">
          <p>
            The two places are at <Scrub value={a} min={1} max={27} label="The first place" show={place} on={setA} /> and <Scrub value={b} min={1} max={27} label="The second place" show={place} on={setB} /> of the height.
          </p>
          <p>Above: push at the first, measure at the second. It gives way by {value.toFixed(3)}.</p>
          <p>Below: push at the second, measure at the first. It gives way by {gives(rope, b / 28, a / 28).toFixed(3)}.</p>
          <p className="big">{a === b ? "Here both are the same experiment." : "The two numbers are equal."}</p>
        </Said>
      </div>
      <p className="lab">The rope is laid on its side, with the lower end on the left. The arrow is the push, the point is the mark.</p>
    </>
  );
}
