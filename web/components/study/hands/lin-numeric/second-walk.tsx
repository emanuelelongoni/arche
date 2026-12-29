"use client";

import { useRef, useState } from "react";
import { Grip, Scrub } from "../kit";
import { dec } from "../numbers";
import { unit, type Vec } from "../lin-svd/plane";
import { conjugate, height, inner, lowest } from "./calc";

const [CX, CY] = [360, 180];
const START: Vec = [-2.9, 1.1];
/** The hand of a walk stands this many pixels from the beginning of the walk. */
const HAND = 65;
/** The scale at which the whole level line of the start fits the picture. No walk leaves this line, and the scale stays while a hand is pulled. */
const scale = (n: number) => Math.min(330 / Math.hypot(START[0], START[1] * Math.sqrt(n)), 165 / Math.hypot(START[0] / Math.sqrt(n), START[1]));

/** A narrow valley: the reader chooses the directions of two walks, and sees whether the second one spoils the first. */
export default function SecondWalk() {
  const [n, setN] = useState(6);
  const [p, setP] = useState(150);
  const [q, setQ] = useState(60);
  const S = scale(n);
  const P = ([x, y]: Vec) => `${(CX + x * S).toFixed(1)} ${(CY - y * S).toFixed(1)}`;
  const svg = useRef<SVGSVGElement>(null);
  const one = lowest(n, START, unit(p));
  const two = lowest(n, one, unit(q));
  // What a third walk in the first direction would still gain.
  const three = lowest(n, two, unit(p));
  const total = height(n, START);
  const left = height(n, two) / total;
  const spoiled = (height(n, two) - height(n, three)) / total;
  const right = conjugate(n, p);
  const whole = (d: number) => ((Math.round(d) % 180) + 180) % 180;
  const angle = (from: Vec, x: number, y: number) => (Math.atan2(CY - from[1] * S - y, x - CX - from[0] * S) * 180) / Math.PI;
  /** The hand of a walk stands on its line, at a fixed distance and on the side to which one goes. */
  const hand = (from: Vec, deg: number, to: Vec) => {
    const [x, y] = unit(deg);
    const side = (to[0] - from[0]) * x + (to[1] - from[1]) * y < 0 ? -1 : 1;
    return [CX + from[0] * S + side * HAND * x, CY - from[1] * S - side * HAND * y];
  };
  const [ax, ay] = hand(START, p, one);
  const [bx, by] = hand(one, q, two);
  const turnQ = (d: number) => setQ(Math.abs(((d - right + 270) % 180) - 90) < 1.2 ? right : whole(d));
  const there = height(n, one) / total < 1e-9;
  const done = left < 1e-9;
  const product = inner(n, unit(p), unit(q));
  const paired = Math.abs(product) < 1e-9;
  const same = Math.abs(((q - p + 270) % 180) - 90) < 0.01;
  return (
    <>
      <p>
        The valley is √{n} times as long as it is wide, and n = <Scrub value={n} min={1} max={20} px={12} label="The larger eigenvalue; the smaller one is 1" on={setN} /> is the larger eigenvalue of <i>A</i>, beside 1. Turn the two walks. Each one ends at the lowest point of its line.
      </p>
      <svg ref={svg} viewBox="0 0 720 360" className="art" role="group" aria-label="A valley from above, and two walks">
        <defs>
          <clipPath id="second-walk-field">
            <rect x={0} y={0} width={720} height={360} />
          </clipPath>
        </defs>
        <g clipPath="url(#second-walk-field)">
          {[height(n, START), height(n, one), height(n, two)].filter((h) => h > 1e-6).map((h, i) => (
            <ellipse key={i} className="goal" style={{ stroke: "var(--moss)" }} cx={CX} cy={CY} rx={Math.sqrt(2 * h) * S} ry={Math.sqrt((2 * h) / n) * S} />
          ))}
          <path className="hop hop-a" style={{ strokeWidth: 3 }} d={`M${P(START)}L${P(one)}`} />
          <path className="hop hop-b" style={{ strokeWidth: 3 }} d={`M${P(one)}L${P(two)}`} />
          {spoiled > 0.0005 && <path className="guide" d={`M${P(two)}L${P(three)}`} style={{ stroke: "var(--ink-3)", strokeWidth: 2 }} />}
        </g>
        <circle cx={CX} cy={CY} r={5} style={{ fill: "var(--ink)" }} />
        <circle cx={CX + two[0] * S} cy={CY - two[1] * S} r={6} style={{ fill: "var(--other)" }} />
        <Grip svg={svg} x={ax} y={ay} now={Math.round(p)} min={0} max={180} says={`${dec(p, 0)} degrees`} kind="a" label="Direction of the first walk" move={(x, y) => setP(whole(angle(START, x, y)))} nudge={(d) => setP(whole(p + d))} />
        {!there && <Grip svg={svg} x={bx} y={by} now={Math.round(q)} min={0} max={180} says={`${dec(q, 0)} degrees`} kind="b" label="Direction of the second walk" move={(x, y) => turnQ(angle(one, x, y))} nudge={(d) => setQ(whole(q + d))} />}
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7em" } as React.CSSProperties}>
        <p className="big">
          {there ? "You are there after one walk." : paired ? "You are there." : done ? "You are very close to the lowest point." : same ? (p === q ? "The second walk goes along the first one, and gains nothing." : "The second walk goes almost along the first one, and gains next to nothing.") : `After two walks ${left < 0.001 ? "less than 0.1" : dec(left * 100, 1)}% of the height is left.`}
        </p>
        <p>
          {there
            ? "The lowest point happened to lie on your first line."
            : paired
              ? `The two directions are conjugate: ⟨p, Aq⟩ = 0. The angle between them is ${dec(Math.abs(((q - p + 270) % 180) - 90) === 90 ? 90 : Math.abs(((q - p + 270) % 180) - 90), 0)}°. ${n === 1 ? "In a round bowl this is a right angle." : "The second walk has spoiled nothing."}`
              : done
                ? `But not at it. The two directions are not conjugate: for directions of length 1, ⟨p, Aq⟩ is about ${dec(product, 5)}.`
                : spoiled > 0.0005
                  ? `You could now go down in the first direction once more, along the broken line. The second walk has spoiled a part of what the first one had gained.`
                  : "A third walk in the first direction would gain next to nothing."}
        </p>
      </div>
      <p className="hands__acts">
        <button type="button" className="drill__link" onClick={() => setQ((p + 90) % 180)}>
          Second walk at a right angle
        </button>
        <button type="button" className="drill__link" onClick={() => setQ(right)}>
          Second walk in the conjugate direction
        </button>
        <button type="button" className="drill__link" onClick={() => setP((Math.atan2(n * START[1], START[0]) * 180) / Math.PI)}>
          First walk in the steepest direction
        </button>
      </p>
    </>
  );
}
