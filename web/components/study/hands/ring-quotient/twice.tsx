"use client";

import { useState, type ReactNode } from "react";
import { Scrub } from "../kit";
import { upTo } from "./integers";
import { HIGH, WIDE, formula, inPicture, run, said, same, take, type G, type Step } from "./two-runs";
import "./twice.css";

const U = 40;
const at = ([a, b]: G) => [(WIDE + 0.5 + a) * U, (HIGH + 0.5 - b) * U] as const;
const ZERO: G = [0, 0];
const ALL: G[] = upTo(2 * WIDE + 1).flatMap((i) => upTo(2 * HIGH + 1).map((j) => [i - WIDE, j - HIGH] as const));
const STEPS: [Step, ReactNode, string][] = [
  ["plus", <>+ <i>x</i></>, "Add x"],
  ["minus", <>− <i>x</i></>, "Subtract x"],
  ["turn", <>· <i>i</i></>, "Multiply by i"],
  ["up", "+ 1", "Add 1"],
  ["down", "− 1", "Subtract 1"],
];
const LONGEST = 14;
/** It opens after two steps of a calculation with i = 2. */
const FIRST: Step[] = ["minus", "turn"];
const Z = ({ z }: { z: G }) => <>{said(z).split("i").flatMap((t, k) => (k ? [<i key={k}>i</i>, t] : [t]))}</>;

/** The reader calculates with x = i − n, and the page does the same with 0 in the place of x. What comes out where the second run gives 0 must become zero. */
export default function Twice() {
  const [n, setN] = useState(2);
  const [steps, setSteps] = useState<Step[]>(FIRST);
  const [found, setFound] = useState<G[]>([[2, -1], [1, 2]]);
  const [stop, setStop] = useState("");
  const x: G = [-n || 0, 1];
  const [z, w] = [run(steps, x), run(steps, ZERO)];
  const go = (step: Step) => {
    if (steps.length === LONGEST) return setStop("This is long enough. Begin a new calculation. The dark points stay.");
    const [z1, w1] = [take(z, step, x), take(w, step, ZERO)];
    if (!inPicture(z1) || !inPicture(w1)) return setStop("This step leads out of the picture. Take another one.");
    setStop("");
    setSteps([...steps, step]);
    if (same(w1, ZERO) && !same(z1, ZERO) && !found.some((g) => same(g, z1))) setFound([...found, z1]);
  };
  const again = () => (setSteps([]), setStop(""));
  const dark = (g: G) => same(g, ZERO) || found.some((h) => same(g, h));
  const [zx, zy] = at(z);
  const [wx, wy] = at(w);
  const verdict = !steps.length
    ? "No step has been taken."
    : same(z, w)
      ? "Twice the same, so this calculation says nothing."
      : !same(w, ZERO)
        ? <>So <Z z={z} /> and <Z z={w} /> become equal. That one of them becomes zero, this does not say.</>
        : same(z, [1, 0])
          ? "So 1 must become zero, and with it every number r = r · 1."
          : <>So <Z z={z} /> must become zero.</>;
  return (
    <>
      <p>
        I decide that <i>i</i> is <Scrub value={n} min={-3} max={3} px={24} label="The integer that i is to be" on={(v) => (setN(v), setFound([]), again())} />, so <i>x</i> = <i>i</i>
        {n ? ` ${n < 0 ? "+" : "−"} ${Math.abs(n)}` : ""} is to be zero. Every step is done twice: once with <i>x</i>, and once with 0 in the place of <i>x</i>.
      </p>
      <svg className="art" viewBox={`0 0 ${(2 * WIDE + 1) * U} ${(2 * HIGH + 1) * U}`} role="img" aria-label={`Squared paper. With x the calculation gives ${said(z)}, and with 0 it gives ${said(w)}. Zero so far: ${[ZERO, ...found].map(said).join(", ")}.`}>
        {ALL.map((g) => {
          const [cx, cy] = at(g);
          return <circle key={g.join()} cx={cx} cy={cy} r={dark(g) ? 9 : 3} className={dark(g) ? "twice__zero" : "twice__net"} />;
        })}
        {!same(z, w) && <line x1={wx} y1={wy} x2={zx} y2={zy} className="twice__apart" />}
        <circle cx={wx} cy={wy} r={17} className="twice__without" />
        <circle cx={zx} cy={zy} r={11} className="twice__with" />
        {([[ZERO, "0"], [[1, 0], "1"], [[0, 1], "i"]] as [G, string][]).map(([g, t]) => (
          <text key={t} x={at(g)[0] + (t === "i" ? -18 : t === "1" ? 14 : 18)} y={at(g)[1] + (t === "0" ? 29 : -12)} className={t === "i" ? "sym" : undefined}>
            {t}
          </text>
        ))}
      </svg>
      <div className="choose" role="group" aria-label="The next step">
        {STEPS.map(([step, sign, name]) => (
          <button key={step} type="button" aria-label={name} onClick={() => go(step)}>
            {sign}
          </button>
        ))}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "8em" } as React.CSSProperties}>
        <p className="big">{formula(steps)}</p>
        <p>
          With <i>x</i> (orange) this is <Z z={z} />. With 0 (ring) it is <Z z={w} />. {verdict}
        </p>
        {stop && <p>{stop}</p>}
      </div>
      {steps.length > 0 && (
        <p className="hands__acts">
          <button type="button" className="drill__link" onClick={again}>
            New calculation
          </button>
          <button type="button" className="drill__link" onClick={() => (setSteps(steps.slice(0, -1)), setStop(""))}>
            One step back
          </button>
        </p>
      )}
    </>
  );
}
