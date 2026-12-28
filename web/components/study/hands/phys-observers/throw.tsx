"use client";

import { useRef, useState } from "react";
import { Choose, Grip, Scrub } from "../kit";
import { dec } from "../numbers";
import { Arrow, Board, plane } from "../ana-plane/parts";
import { num, type Pair } from "../ana-plane/two";
import { tidy } from "./collisions";
import { G } from "./falls";

const GIVEN: { name: string; u: Pair; w: number }[] = [
  { name: "a throw to a friend", u: [3, 7], w: 0 },
  { name: "straight up, seen from a train", u: [0, 6], w: -3 },
  { name: "low and fast", u: [5, 3], w: 0 },
];
/** A metre per second is so long in the arrow, whatever the scale of the path. */
const S = 12;

/** A throw of the reader's own, as somebody sees it who moves along the ground. */
export default function Throw() {
  const [{ u, w }, set] = useState({ u: GIVEN[0].u, w: 0 });
  const box = useRef<SVGSVGElement>(null);
  const side = u[0] - w;
  const long = (2 * u[1]) / G;
  // The arrow keeps its scale while it is pulled. The path gets a smaller one if it is too wide for the drawing.
  const a = plane(230, 160, S);
  const p = plane(230, 160, Math.min(40, 215 / Math.max(1, Math.abs(side) * long)));
  const way = Array.from({ length: 61 }, (_, i) => (i * long) / 60);
  const film = Array.from({ length: Math.floor(long / 0.1) + 1 }, (_, i) => i / 10);
  const at = (t: number): Pair => [side * t, u[1] * t - (G / 2) * t * t];
  const put = (x: number, y: number) => set((s) => ({ ...s, u: [tidy(x, 0.5, -6, 6), tidy(y, 0.5, 2, 8)] }));
  const tip: Pair = [side, u[1]];
  return (
    <>
      <p>Your own throw, as you see it from where you are. Pull the arrow to throw in another way, or begin to walk.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.u.join() === u.join() && g.w === w)} on={(i) => set({ u: GIVEN[i].u, w: GIVEN[i].w })} label="A throw to begin with" />
      <Board
        h={190}
        box={box}
        label={side ? "The path of the ball, a parabola" : "The path of the ball, straight up and down"}
        over={
          <Grip
            svg={box}
            x={a.at(tip)[0]}
            y={a.at(tip)[1]}
            now={u[1]} min={2} max={8}
            says={`${num(u[0])} sideways and ${num(u[1])} up, from the ground`}
            kind="b"
            label="The velocity of the throw"
            move={(x, y) => put(a.back(x, y)[0] + w, a.back(x, y)[1])}
            nudge={(d, upright) => put(u[0] + (upright ? 0 : d / 2), u[1] + (upright ? d / 2 : 0))}
          />
        }
      >
        <path className="pl-axes" d="M0 160H460" />
        <path className="pl-line pl-line--a" d={p.path(way.map(at))} />
        {film.map((t) => (
          <circle key={t} className="pl-speck" cx={p.at(at(t))[0]} cy={p.at(at(t))[1]} r={3} />
        ))}
        <Arrow p={a} to={tip} kind="b" />
          <path className="pl-axes" d={`M12 178H${p.at([1, 0])[0] - 218}`} />
          <text x={p.at([1, 0])[0] - 212} y={182} style={{ textAnchor: "start" }}>1 metre</text>
      </Board>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9.5em" } as React.CSSProperties}>
        <p>
          From the ground the ball leaves with {num(u[0])} metres per second sideways and {num(u[1])} upwards. You move with <Scrub value={w} min={-6} max={6} step={0.5} label="Your own velocity" show={num} on={(v) => set((s) => ({ ...s, w: v }))} /> along the ground.
        </p>
        <p className="big">{side ? `For you it is a parabola, ${dec(Math.abs(side) * long, 1)} metres wide.` : "For you it only goes up and down."}</p>
        <p>
          It is in the air for {dec(long)} seconds, whoever is looking. {side ? "With one velocity of yours the path goes straight up and down. Find it." : `This is the only velocity along the ground that does it. If you also rose with ${num(u[1])} metres per second, you would see a mere fall. A throw is a fall, seen by somebody who moves.`}
        </p>
      </div>
    </>
  );
}
