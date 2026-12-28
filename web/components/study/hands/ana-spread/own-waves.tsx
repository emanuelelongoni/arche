"use client";

import { useRef, useState } from "react";
import { Choose } from "../kit";
import { dec } from "../numbers";
import { One, Pull, Say, back, graph, scale, through } from "../ana-ends/draw";
import { breaks, jumps, value } from "./waves";

const GIVEN = [
  { name: "a hill", f: [0, 1.5, 0.5, 0, 0] },
  { name: "the second film", f: [1, 0, 0, 0, 0] },
  { name: "two steps down", f: [2, 1, 1, 0, 0] },
  { name: "only upwards", f: [0, 0.5, 1, 1.5, 2] },
];
const [A, B] = [-1, 8];
const X = scale(A, B, 30, 570);
const U = scale(0, 2, 120, 24);
const V = scale(0, 2, 290, 180);

/** A start of straight pieces for u_t + u u_x = 0: every value with its own speed, and what is really kept. */
export default function OwnWaves() {
  const [f, put] = useState(GIVEN[0].f);
  const [t, set] = useState(1.6);
  const svg = useRef<SVGSVGElement>(null);
  const born = breaks(f);
  const now = jumps(f, t, A, 14);
  const carried: [number, number][] = [[-30, f[0]], ...f.map((v, i): [number, number] => [i + t * v, v]), [40, f[f.length - 1]]];
  const line = through(carried.map(([x, v]) => [X(x), V(v)]));
  return (
    <>
      <p>Draw a start with the five points. Then let the time run: every value moves to the right with the speed that it says.</p>
      <Choose names={GIVEN.map((s) => s.name)} at={GIVEN.findIndex((s) => s.f.join() === f.join())} on={(i) => put(GIVEN[i].f)} label="A start to begin with" />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 600 310" className="art" role="group" aria-label={`The start, and the film at the time ${dec(t)}`}>
          <path className="axis" d="M30 120H570M30 290H570" />
          <path className="pl-pale" d={through([[30, U(f[0])], ...f.map((v, i): [number, number] => [X(i), U(v)]), [570, U(f[4])]])} />
          {f.map((v, i) => (
            <One key={i} svg={svg} along="y" x={X(i)} y={U(v)} v={v} lo={0} hi={2} step={0.1} to={back(0, 2, 120, 24)} kind="a" label={`The value of the start at ${i}`} on={(to) => put(f.map((u, j) => (j === i ? to : u)))} />
          ))}
          <svg x={30} y={160} width={540} height={150} viewBox="30 160 540 150">
            <path className="pl-dots" d={line} />
          </svg>
          <path className="pl-a" d={graph((x) => value(f, x, t), A, B, X, V, 540)} />
          {now.filter((j) => j.at < B).map((j) => (
            <path key={j.at.toFixed(3)} className="pl-b" d={`M${X(j.at).toFixed(1)} ${V(j.from).toFixed(1)}V${V(j.to).toFixed(1)}`} />
          ))}
        </svg>
        <Say tall="15em">
          <p className="big">{born === null ? "Nothing ever breaks." : t < born ? `It will break at the time ${dec(born)}.` : t === born || !now.length ? "Now it breaks." : now.length === 1 ? "One jump runs." : `${now.length} jumps run.`}</p>
          {born === null ? (
            <p>Your start falls nowhere, so no value catches up with another. The film follows the dotted line for ever.</p>
          ) : t < born ? (
            <p>Where your start falls most steeply, it falls by {dec(1 / born)} on a unit of length. The values behind are faster by just that much.</p>
          ) : (
            <>
              {now.slice(0, 2).map((j) => (
                <p key={j.at.toFixed(3)}>
                  At {dec(j.at)}{j.at < B ? "" : ", to the right of this picture,"} from {dec(j.from)} down to {dec(j.to)}. Its speed is the mean, {dec((j.from + j.to) / 2)}.
                </p>
              ))}
              <p>The dotted line would need several values at one place. The jump cuts off as much on one side as it fills on the other.</p>
            </>
          )}
        </Say>
      </div>
      <Pull name="The time" says={`time ${dec(t)}`} value={t} min={0} max={4} step={0.02} on={set} />
    </>
  );
}
