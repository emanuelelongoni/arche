"use client";

import { contour, frame, trace, type Box } from "../contours";
import { Choose, Scrub, kept, signed } from "../kit";
import { dec } from "../numbers";
import { extremes, value, verdict, type Form } from "./forms";
import "../ana-contract/maps.css";

const GIVEN: { name: string; m: Form }[] = [
  { name: "the one above", m: { A: 2, B: 4, C: 2 } },
  { name: "a pit", m: { A: 3, B: 1, C: 2 } },
  { name: "a level valley", m: { A: 1, B: 1, C: 1 } },
  { name: "x² + y⁴", m: { A: 2, B: 0, C: 0 } },
];
const own = kept(GIVEN[0].m);
const BOX: Box = { x: [-2, 2], y: [-2, 2] };
const { X, Y, P } = frame(BOX, 450, 450, 5, 5);
const NAME = { pit: "A pit.", peak: "A peak.", pass: "A pass.", silent: "The test says nothing." };

/** A form with three numbers that the reader pulls: its contour lines, its least and greatest value on the circle, and the verdict of the test. */
export default function OwnForm() {
  const m = own.use();
  const { A, B, C } = m;
  const d = A * C - B * B;
  const v = verdict(m);
  const [lo, hi] = extremes(m);
  const most = Math.max(Math.abs(lo.value), Math.abs(hi.value)) || 1;
  const pull = (k: keyof Form) => <Scrub value={m[k]} min={-9} max={9} label={`The number ${k}`} on={(n) => own.set({ [k]: n })} />;
  const none = !A && !B && !C;
  const arm = ({ at: [x, y] }: { at: number[] }, kind: string) => <path className={`drawn ${kind}`} d={`M${P([-x, -y])}L${P([x, y])}`} />;
  return (
    <>
      <p>
        Pull the numbers: <i>A</i> = {pull("A")}, <i>B</i> = {pull("B")}, <i>C</i> = {pull("C")}. The map shows the form <i>As</i>² + 2<i>Bst</i> + <i>Ct</i>², with broken lines where it is negative.
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.m.A === A && g.m.B === B && g.m.C === C)} on={(i) => own.set(GIVEN[i].m)} label="A form to begin with" />
      <div className="duo">
        <svg viewBox="0 0 460 460" className="art art--square" role="img" aria-label="Contour lines of the form, and the circle of the vectors of length 1">
          {!none &&
            [-3, -1.8, -0.9, -0.3, 0.3, 0.9, 1.8, 3].map((k) => <path key={k} className={`land${k < 0 ? " land--low" : ""}`} d={trace(contour((x, y) => value(m, [x, y]), k * most, BOX, 48), P)} />)}
          <circle className="goal" cx={X(0)} cy={Y(0)} r={450 / 4} />
          {!none && hi.value - lo.value > 1e-9 && arm(hi, "")}
          {!none && hi.value - lo.value > 1e-9 && arm(lo, "drawn--b")}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
          <p className="big">
            <i>AC</i> − <i>B</i>² = {signed(d)}. {NAME[v]}
          </p>
          <p>
            On the circle the form has the least value {dec(lo.value)}, {hi.value - lo.value > 1e-9 ? "in the direction of the orange bar, " : ""}and the greatest value {dec(hi.value)}{hi.value - lo.value > 1e-9 ? ", in the direction of the green one" : ""}.
          </p>
          <p>
            {v === "pit"
              ? `So m = ${dec(lo.value)} is the common margin: Q(h) ≥ m|h|² for every h.`
              : v === "peak"
                ? "Both are negative, so the form is negative for every h ≠ 0."
                : v === "pass"
                  ? A > 0 && C > 0
                    ? "On both axes it is positive. But between them it is negative."
                    : A < 0 && C < 0
                      ? "On both axes it is negative. But between them it is positive."
                      : "It takes both signs, so there are ways up and ways down."
                  : none
                    ? "The form is 0 everywhere. All depends on terms of higher order."
                    : `Along the ${Math.abs(lo.value) < 1e-9 ? "orange" : "green"} bar the form is 0. There the terms of higher order decide, and the form does not know them.`}
          </p>
        </div>
      </div>
    </>
  );
}
