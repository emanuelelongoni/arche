"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { clamp } from "../numbers";
import { Said } from "../ana-complex/plane";
import { degrees, home, walk, type Pair } from "./complex";
import "./complex.css";

const ODD = degrees([3, 4]);
const [W, H] = [400, 340];
const word = (n: number, one: string, many: string) => `${n === 1 ? "one" : n === 2 ? "two" : n === 3 ? "three" : n} ${n === 1 ? one : many}`;

/** The walk, as large as the picture allows, with a mark where it begins. */
function Way({ pts }: { pts: Pair[] }) {
  const [xs, ys] = [pts.map((p) => p[0]), pts.map((p) => p[1])];
  const [x0, x1, y0, y1] = [Math.min(...xs), Math.max(...xs), Math.min(...ys), Math.max(...ys)];
  const s = Math.min((W - 60) / (x1 - x0), (H - 60) / Math.max(y1 - y0, 0.01), 130);
  const at = ([x, y]: Pair): [number, number] => [W / 2 + (x - (x0 + x1) / 2) * s, H / 2 - (y - (y0 + y1) / 2) * s];
  const last = at(pts[pts.length - 1]);
  return (
    <>
      <path className="cx-walk" d={`M${pts.map((p) => at(p).map((v) => v.toFixed(1)).join(" ")).join("L")}`} />
      {pts.length < 26 && pts.map((p, i) => <circle key={i} className="dot-a" cx={at(p)[0].toFixed(1)} cy={at(p)[1].toFixed(1)} r={4.5} />)}
      <circle className="dot-b" cx={at([0, 0])[0].toFixed(1)} cy={at([0, 0])[1].toFixed(1)} r={9} />
      <circle className="cx-end" cx={last[0].toFixed(1)} cy={last[1].toFixed(1)} r={6} />
    </>
  );
}

/** A walk that turns by the same angle after every step, and beside it the directions of its steps on a circle. */
export default function Walk() {
  const [kind, choose] = useState(0);
  const [[k, n], turn] = useState<[number, number]>([2, 7]);
  const [m, go] = useState(9);
  const back = home(k, n);
  const [angle, steps] = kind ? [ODD, m] : [(360 * k) / n, back ? back.steps : 5];
  const R = 130;
  const on = (i: number, r = R): [string, string] => {
    const a = (((i * angle) % 360) * Math.PI) / 180;
    return [(W / 2 + r * Math.cos(a)).toFixed(1), (H / 2 - r * Math.sin(a)).toFixed(1)];
  };
  return (
    <>
      <Choose names={["a part of a whole turn", "the angle of 3 + 4i"]} at={kind} on={choose} label="The angle of the turn" />
      <p>
        {kind ? (
          <>
            Turn by 53.13010…° after every step, and take <Scrub value={m} min={1} max={90} px={7} label="How many steps" on={go} /> steps.
          </>
        ) : (
          <>
            After every step turn by <Scrub value={k} min={0} max={n} px={18} label="How many parts" on={(v) => turn([v, n])} /> parts, if the whole turn has <Scrub value={n} min={2} max={16} px={18} label="Parts of a whole turn" on={(v) => turn([clamp(k, 0, v), v])} /> parts.
          </>
        )}
      </p>
      <div className="duo duo--even">
        <svg viewBox={`0 0 ${W} ${H}`} className="art art--square" role="img" aria-label="The walk. A ring marks its beginning.">
          <Way pts={walk(angle, steps)} />
        </svg>
        <svg viewBox={`0 0 ${W} ${H}`} className="art art--square" role="img" aria-label="The directions of the steps on a circle round 0">
          <circle className="cx-circle" cx={W / 2} cy={H / 2} r={R} />
          <path className="cx-cross" d={Array.from({ length: back || kind ? steps : 1 }, (_, i) => `M${W / 2} ${H / 2}L${on(i).join(" ")}`).join("")} />
          {Array.from({ length: back || kind ? steps : 1 }, (_, i) => (
            <g key={i}>
              <circle className={i ? "dot-a" : "dot-b"} cx={on(i)[0]} cy={on(i)[1]} r={i ? 5 : 9} />
              {steps < 17 && (
                <text className="cx-small" x={on(i, R + 22)[0]} y={+on(i, R + 22)[1] + 6}>
                  {i + 1}
                </text>
              )}
            </g>
          ))}
        </svg>
      </div>
      <Said tall="6.5em">
        <p className="big">{kind ? "Not home." : !back ? "Never home." : `Home after ${word(back.steps, "step", "steps")}.`}</p>
        <p>
          {kind
            ? `${m === 1 ? "This is the first step" : "No direction has occurred twice"}. All steps lie in one ring between two circles, however long you walk.`
            : !back
              ? "Whoever does not turn, or turns once round, goes straight on."
              : `Meanwhile you have turned round ${back.rounds === 1 ? "once" : back.rounds === 2 ? "twice" : `${back.rounds} times`}. ${back.steps === n ? `The fraction ${k}/${n} is in lowest terms, so all ${n} directions occur.` : `The fraction ${k}/${n} can be shortened to ${back.rounds}/${back.steps}, so only ${back.steps} of the ${n} directions occur.`}`}
        </p>
      </Said>
    </>
  );
}
