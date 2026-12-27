"use client";

import { useRef } from "react";
import { Choose, Grip, kept } from "../kit";
import { clamp } from "../numbers";
import { norm, say, type Num } from "../ring-quadratic/ring";
import { R5, answer, failing, holds, ideal, inI, index, wins } from "./game";
import "../ring-quadratic/grid.css";
import "./near.css";

/** What was named, and the reader's own answer to it. */
const own = kept<{ a: Num; b: Num }>({ a: [4, 2], b: [2, 0] });
const GIVEN: Num[] = [[4, 2], [6, 0], [1, 1], [2, 0], [10, 0]];
const [X, Y, DX, DY] = [11, 5, 23, 42];
const [W, H] = [2 * X * DX + 40, 2 * Y * DY + 40];
const at = ([x, y]: Num) => [W / 2 + x * DX, H / 2 - y * DY];
const POINTS: Num[] = [];
for (let y = -Y; y <= Y; y++) for (let x = -X; x <= X; x++) if (inI([x, y])) POINTS.push([x, y]);
const and = (all: string[]) => (all.length < 2 ? all[0] : `${all.slice(0, -1).join(", ")} and ${all.at(-1)}`);

/** Around (x, y) the nearest place of the grid that belongs to I. */
function snap(x: number, y: number): Num {
  const v = clamp(Math.round(y), -Y, Y);
  const u = 2 * Math.round((x - Math.abs(v % 2)) / 2) + Math.abs(v % 2);
  const edge = X - ((X - Math.abs(v)) % 2 ? 1 : 0);
  return [clamp(u, -edge, edge), v];
}

/** The game with the ideal of 2 and 1 + √−5. `name`: the reader names a number, and the page answers. `answer`: the page has named it, and the reader answers. */
export default function OwnGame({ show = "name" }: { show?: "name" | "answer" }) {
  const { a, b } = own.use();
  const svg = useRef<SVGSVGElement>(null);
  const mine = show === "answer";
  const none = !a[0] && !a[1];
  const second = mine ? b : none ? null : answer(a);
  const all = second ? [a, second] : [a];
  const J = ideal(mine ? all : [a]);
  const won = second !== null && wins(a, second);
  const [ax, ay] = at(a);
  const set = (z: Num) => own.set(mine ? { b: z } : { a: z });
  const z = mine ? b : a;
  const [zx, zy] = at(z);
  const bad = second && !none ? failing(a, second) : [];
  const nudge = (d: number, up: boolean) => set(snap(z[0] + (up ? (Math.abs(z[1]) % 2 ? -1 : 1) : 2 * d), z[1] + (up ? d : 0)));
  return (
    <>
      <p>{mine ? "Now you answer. Choose what I name, and pull your number to a good place." : "Name a number of I: pull the green point. I answer with the orange ring."}</p>
      {mine && <Choose names={GIVEN.map((g) => say(R5, g))} at={GIVEN.findIndex((g) => g.join() === a.join())} on={(i) => own.set({ a: GIVEN[i] })} label="The number that was named" />}
      <div className="duo">
        <svg ref={svg} viewBox={`0 0 ${W} ${H}`} className="art art--square" role="group" aria-label={!mine ? "The multiples of your number among the numbers of I" : won ? "All numbers of I are reached" : "Not all numbers of I are reached"}>
          <path className="guide" d={`M8 ${H / 2}H${W - 8}M${W / 2} 8V${H - 8}`} />
          {POINTS.map((p) => (
            <circle key={p.join()} cx={at(p)[0]} cy={at(p)[1]} r={holds(J, p) ? 5.5 : 4} className={holds(J, p) ? "rq-on" : "rn-miss"} />
          ))}
          {mine ? <circle cx={ax} cy={ay} r={13} className="rn-named" /> : second && <circle cx={at(second)[0]} cy={at(second)[1]} r={13} className="rq-far" />}
          <Grip svg={svg} x={zx} y={zy} now={z[0]} says={say(R5, z)} kind={mine ? "b" : "a"} label={mine ? "Your answer" : "The number that you name"} move={(x, y) => set(snap((x - W / 2) / DX, (H / 2 - y) / DY))} nudge={nudge} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "12em" } as React.CSSProperties}>
          <p className="lab">all points: I. Dark: {mine ? "what the two numbers generate" : "the multiples of your number"}</p>
          {none ? (
            <>
              <p className="big">0 is not allowed.</p>
              <p>{mine ? "" : "With 0 I would have to find a single generator of I, and there is none."}</p>
            </>
          ) : !mine ? (
            <>
              <p className="big">
                You say {say(R5, a)}. I say {say(R5, second!)}.
              </p>
              <p>
                Alone your number generates only its own multiples, one of every {norm(R5, a) / 2} numbers of I. Together with mine it generates every number of I, also 2 and 1 + √−5.
              </p>
            </>
          ) : (
            <>
              <p className="big">{won ? "You win." : !b[0] && !b[1] ? "0 does not help." : `Not yet: ${say(R5, a)} and ${say(R5, b)} do not generate I.`}</p>
              <p>
                {won
                  ? `${say(R5, a)} and ${say(R5, b)} together generate I. ${wins(a, [b[0] + 2, b[1]]) ? "" : `With ${say(R5, [b[0] + 2, b[1]])} it would have failed.`}`
                  : `You reach one of every ${index([a, b]) / 2} numbers of I. ${bad.length ? `At the ${bad.length === 1 ? "point" : "points"} ${and(bad)} both numbers have the value 0 on the line I/PI.` : ""}`}
              </p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
