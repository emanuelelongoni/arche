"use client";

import { useRef, useState } from "react";
import { Choose, Grip, Scrub } from "../kit";
import { dec } from "../numbers";
import { send, singular, unit, type Map2, type Vec } from "../lin-svd/plane";
import { inverse, len, power } from "./calc";

const [CX, CY] = [230, 185];
const ROUND = Array.from({ length: 121 }, (_, i) => unit(i * 3));
const path = (points: Vec[], k: number) => `M${points.map(([x, y]) => `${(CX + x * k).toFixed(1)} ${(CY - y * k).toFixed(1)}`).join("L")}`;
/** Decimals, and whole numbers for large ones. */
const short = (v: number) => dec(v, v >= 20 ? 0 : 2);

/** An error made after some steps, and the same error sent back to the beginning. The reader takes the steps and the error. */
export default function SentHome() {
  const [kind, setKind] = useState(1);
  const [deg, setDeg] = useState(35);
  const [l, setL] = useState(1);
  const [k, setK] = useState(2);
  const [f, setF] = useState<Vec>([0.8, 0.4]);
  const svg = useRef<SVGSVGElement>(null);
  const [c, s] = unit(deg);
  const g: Map2 = kind ? { a: 1, b: 0, c: l, d: 1 } : { a: c, b: -s, c: s, d: c };
  const back = power(inverse(g), k);
  const home = send(back, f);
  const most = singular(back)[0];
  const [before, after] = [len(f), len(home)];
  const zoom = 150 / Math.max(1, most);
  /** The error stays in the disc, so that its image stays in the image of the disc, which fits the second picture. */
  const put = (x: number, y: number) => {
    const far = Math.max(1, Math.hypot(x, y));
    const [a, b] = [(x / far) * 50, (y / far) * 50];
    const near: Vec = [Math.round(a) / 50, Math.round(b) / 50];
    setF(len(near) > 1 ? [Math.trunc(a) / 50, Math.trunc(b) / 50] : near);
  };
  return (
    <>
      <p>
        Take <Scrub value={k} min={1} max={6} px={24} label="Number of steps" on={setK} /> {k === 1 ? "step" : "steps"}, and let the last one leave an error behind. Each step is
      </p>
      <Choose names={["a rotation", "a step of elimination"]} at={kind} on={setKind} label="Kind of step" />
      <p>
        {kind ? (
          <>
            It adds <Scrub value={l} min={-3} max={3} step={0.5} px={18} show={(v) => dec(v, 1)} label="Multiplier" on={setL} /> times the first entry to the second one.
          </>
        ) : (
          <>
            It turns the plane by <Scrub value={deg} min={-180} max={180} step={5} px={6} show={(v) => `${dec(v, 0)}°`} label="Angle of the rotation" on={setDeg} />.
          </>
        )}
      </p>
      <div className="duo duo--even">
        <svg ref={svg} viewBox="0 0 460 390" className="art art--square" role="group" aria-label="The error where it was made">
          <path className="goal" style={{ stroke: "var(--moss)" }} d={path(ROUND, 150)} />
          <path className="hop hop-b" d={path([[0, 0], f], 150)} />
          <Grip svg={svg} x={CX + f[0] * 150} y={CY - f[1] * 150} now={f[0]} min={-1} max={1} says={`${dec(f[0])} and ${dec(f[1])}`} kind="b" label="The error" move={(x, y) => put((x - CX) / 150, (CY - y) / 150)} nudge={(d, u) => (u ? put(f[0], f[1] + d / 25) : put(f[0] + d / 25, f[1]))} />
          <text x={CX} y={382}>
            where it was made
          </text>
        </svg>
        <svg viewBox="0 0 460 390" className="art art--square" role="img" aria-label="The error sent back to the beginning">
          <path className="goal" style={{ stroke: "var(--moss)" }} d={path(ROUND.map((u) => send(back, u)), zoom)} />
          <path className="hop hop-b" d={path([[0, 0], home], zoom)} />
          <circle cx={CX + home[0] * zoom} cy={CY - home[1] * zoom} r={7} className="dot-b" />
          <text x={CX} y={382}>
            at the beginning{zoom < 149 ? ", drawn smaller" : ""}
          </text>
        </svg>
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6.5em" } as React.CSSProperties}>
        <p className="big">{before === 0 ? "No error, and nothing to send home." : `It was ${short(before)} long, and it comes home ${short(after)} long.`}</p>
        <p>
          {!kind
            ? "A rotation backwards is a rotation. Whatever the angle, the number of steps and the error are, the length stays."
            : l === 0
              ? "This step changes nothing, so the error stays what it was."
              : after < before * 0.999
                ? `This error is lucky. The worst one of the same length comes home ${short(most)} times as long. Turn yours, and see how near you can come to that.`
                : `The worst error for ${k === 1 ? "this step" : "these steps"} comes home ${short(most)} times as long. Take more steps, and it grows further.`}
        </p>
      </div>
    </>
  );
}
