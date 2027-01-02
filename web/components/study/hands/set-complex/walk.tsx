"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { clamp, dec } from "../numbers";
import { Said } from "../ana-complex/plane";
import { centre, degrees, home, past, record, walk, type Pair } from "./complex";
import "./complex.css";

const ODD = degrees([3, 4]);
const MOST = 90;
const RECORDS = Array.from({ length: MOST }, (_, i) => i + 1).filter((m) => record(ODD, m));
const [W, H] = [400, 340];
const word = (n: number, one: string, many: string) => `${n === 1 ? "one" : n === 2 ? "two" : n === 3 ? "three" : n} ${n === 1 ? one : many}`;

/** The walk, with a mark where it begins, and the circle that carries all its corners. */
function Way({ pts, turn }: { pts: Pair[]; turn: number }) {
  const c = centre(turn);
  const r = c ? Math.hypot(...c) : 0;
  const s = c ? (H / 2 - 22) / r : Math.min((W - 60) / (pts.length - 1), 130);
  const [mx, my] = c ?? [(pts.length - 1) / 2, 0];
  const at = ([x, y]: Pair): [string, string] => [(W / 2 + (x - mx) * s).toFixed(1), (H / 2 - (y - my) * s).toFixed(1)];
  const last = at(pts[pts.length - 1]);
  return (
    <>
      {c && <circle className="cx-circle" cx={W / 2} cy={H / 2} r={(r * s).toFixed(1)} />}
      {c && <path className="guide" d={`M${at([0, 0]).join(" ")}L${at(c).join(" ")}L${at([1, 0]).join(" ")}`} />}
      <path className="cx-walk" style={{ strokeWidth: pts.length > 45 ? 0.9 : pts.length > 26 ? 1.5 : undefined }} d={`M${pts.map((p) => at(p).join(" ")).join("L")}`} />
      {pts.length < 26 && pts.map((p, i) => <circle key={i} className="dot-a" cx={at(p)[0]} cy={at(p)[1]} r={4.5} />)}
      {c && <circle className="cx-middle" cx={W / 2} cy={H / 2} r={5} />}
      <circle className="dot-b" cx={at([0, 0])[0]} cy={at([0, 0])[1]} r={9} />
      <circle className="cx-end" cx={last[0]} cy={last[1]} r={6} />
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
  const off = past(ODD, m);
  const next = RECORDS.find((r) => r > m);
  const near = kind === 1 && Math.abs(off) < 1;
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
            Turn by 53.13010…° after every step, and take <Scrub value={m} min={1} max={MOST} px={7} label="How many steps" on={go} /> steps.
          </>
        ) : (
          <>
            After every step turn by <Scrub value={k} min={0} max={n} px={18} label="How many parts" on={(v) => turn([v, n])} /> parts, if the whole turn has <Scrub value={n} min={2} max={16} px={18} label="Parts of a whole turn" on={(v) => turn([clamp(k, 0, v), v])} /> parts.
          </>
        )}
      </p>
      {kind === 1 && (
        <div className="choose" role="group" aria-label="Walk on">
          <button type="button" disabled={m === MOST} onClick={() => go(Math.min(m + 10, MOST))}>
            {m > MOST - 10 && m < MOST ? `On to ${MOST} steps` : "Ten steps more"}
          </button>
          <button type="button" disabled={!next} onClick={() => next && go(next)}>
            On until home is nearer than ever
          </button>
        </div>
      )}
      <div className="duo duo--even">
        <svg viewBox={`0 0 ${W} ${H}`} className="art art--square" role="img" aria-label={kind || back ? "The walk, and the circle through all its corners. A ring marks its beginning." : "The walk goes straight on. A ring marks its beginning."}>
          <Way pts={walk(angle, steps)} turn={angle} />
        </svg>
        <svg viewBox={`0 0 ${W} ${H}`} className="art art--square" role="img" aria-label="The directions of the steps on a circle round 0">
          <circle className="cx-circle" cx={W / 2} cy={H / 2} r={R} />
          <path className="cx-cross" style={{ strokeWidth: steps > 25 ? 0.6 : undefined }} d={Array.from({ length: back || kind ? steps : 1 }, (_, i) => `M${W / 2} ${H / 2}L${on(i).join(" ")}`).join("")} />
          {Array.from({ length: back || kind ? steps : 1 }, (_, i) => (
            <g key={i}>
              <circle className={i ? "dot-a" : "dot-b"} cx={on(i)[0]} cy={on(i)[1]} r={i ? (steps > 25 ? 3 : 5) : 9} />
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
        <p className="big">{kind ? (near ? "Is this home?" : "Not home.") : !back ? "Never home." : `Home after ${word(back.steps, "step", "steps")}.`}</p>
        <p>
          {kind
            ? near
              ? `You have turned by ${m} · 53.13010…°, and this is ${Math.round((m * ODD) / 360)} whole turns and ${dec(off, 2)}°.`
              : m === 1
                ? "This is the first step. All the others will end on the same circle."
                : RECORDS.includes(m)
                  ? `You have never been so near to home since the first step, but your direction is still ${dec(Math.abs(off), 2)}° away from the first one.`
                  : "You stand on the circle again, at a new place. Walk on until you believe that you are home."
            : !back
              ? "Without a turn, or with a whole one, you go straight on. This walk has no circle."
              : `Meanwhile you have turned round ${back.rounds === 1 ? "once" : back.rounds === 2 ? "twice" : `${back.rounds} times`}. ${back.steps === n ? `The fraction ${k}/${n} is in lowest terms, so all ${n} directions occur.` : `The fraction ${k}/${n} can be shortened to ${back.rounds}/${back.steps}, so only ${back.steps} of the ${n} directions occur.`}`}
        </p>
      </Said>
    </>
  );
}
