"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { Said, round } from "../ana-shared/plot";
import { contour, kind, range, value, type Form } from "./shapes";

const [C, ONE, R] = [235, 62, 3.4];
const LEVELS = [0.5, 2, 4.5, 8];
const SAYS = { pit: "A pit.", peak: "A peak.", pass: "A pass.", silent: "The form does not decide." };
const num = (v: number) => v.toFixed(2).replace("-", "−");
const at = ([x, y]: [number, number]) => `${round(C + ONE * x)} ${round(C - ONE * y)}`;

/** The contour lines of a form in two variables, and its values on the unit circle. */
export default function Forms() {
  const [f, setF] = useState<Form>([1, 2, 1]);
  const put = (i: number) => (v: number) => setF(f.map((w, j) => (j === i ? v : w)) as Form);
  const [least, most] = range(f);
  const n = f[0] * f[2] - f[1] * f[1];
  const arcs = Array.from({ length: 72 }, (_, i) => ({ i, v: value(f, ((i + 0.5) * Math.PI) / 36) }));
  return (
    <>
      <p>
        <Scrub value={f[0]} min={-4} max={4} label="The number before x squared" on={put(0)} /> x² + 2 · <Scrub value={f[1]} min={-4} max={4} label="The number b in twice b times x y" on={put(1)} /> xy + <Scrub value={f[2]} min={-4} max={4} label="The number before y squared" on={put(2)} /> y²
      </p>
      <div className="duo">
        <svg viewBox="0 0 470 470" className="art art--square" role="img" aria-label={`Contour lines of the form. ${SAYS[kind(f)]}`}>
          <path className="axis" d={`M20 ${C}H450M${C} 20V450`} />
          {LEVELS.flatMap((v) => [v, -v]).map((v) => contour(f, v, R).map((p, i) => <path key={`${v} ${i}`} className={v > 0 ? "rl-thin" : "rl-dash"} d={`M${p.map(at).join("L")}`} />))}
          {arcs.map(({ i, v }) => (
            <path key={i} className={v > 1e-9 ? "rl-a" : v < -1e-9 ? "rl-b" : "rl-thin"} d={`M${at([Math.cos((i * Math.PI) / 36), Math.sin((i * Math.PI) / 36)])}L${at([Math.cos(((i + 1) * Math.PI) / 36), Math.sin(((i + 1) * Math.PI) / 36)])}`} />
          ))}
        </svg>
        <Said tall="12em">
          <p className="big">{SAYS[kind(f)]}</p>
          <p>
            ac − b² = {f[0]} · {f[2]} − {f[1] * f[1]} = {num(n).replace(".00", "")}.
          </p>
          <p>
            On the unit circle the least value is {num(least)}, and the largest is {num(most)}.
          </p>
          <p>{kind(f) === "pit" ? "The least value is the margin for all directions." : kind(f) === "silent" ? "In some direction the value is 0. There it depends on what is left beyond the second order." : kind(f) === "pass" ? "Some directions go up, others go down." : "In all directions it goes down, by at least a common margin."}</p>
        </Said>
      </div>
      <p className="lab">Contour lines above zero are drawn through, those below are dashed. The circle is green where the form is positive, and orange where it is negative.</p>
    </>
  );
}
