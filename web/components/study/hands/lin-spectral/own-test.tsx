"use client";

import { Choose, Scrub, kept, signed } from "../kit";
import { say } from "../lin-det/parts";
import { Ratio, Triple, and } from "../lin-shared/parts";
import { system } from "./tests3";
import "./own-test.css";

const GIVEN: { name: string; A: number[][]; b: number[] }[] = [
  { name: "the example", A: [[1, -1, 0], [0, 2, 0], [1, 1, 0]], b: [1, 4, 5] },
  { name: "round a triangle", A: [[1, -1, 0], [0, 1, -1], [-1, 0, 1]], b: [3, 2, 1] },
  { name: "all rows alike", A: [[1, 2, 1], [1, 2, 1], [2, 4, 2]], b: [1, 1, 3] },
  { name: "no test", A: [[1, 1, 0], [0, 1, 1], [1, 0, 1]], b: [2, 0, 1] },
];
/** The reader's own three equations. */
const own = kept({ A: GIVEN[0].A, b: GIVEN[0].b });
const NAMES = ["x", "y", "z"];
const COUNT = ["no", "one", "two", "three"];

/** Three equations of the reader's own, with all tests for the right sides. */
export default function OwnTest() {
  const { A, b } = own.use();
  const { rank, tests, zero, x } = system(A, b);
  const values = tests.map((w) => w.reduce((s, c, i) => s + c * b[i], 0));
  const n = tests.length;
  return (
    <>
      <p>Change the numbers in front of the unknowns, or on the right. Or begin with</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.A.join() === A.join())} on={(i) => own.set({ A: GIVEN[i].A, b: GIVEN[i].b })} label="Equations to begin with" />
      <div className="duo">
        <div className="eqs">
          {A.map((r, i) => (
            <p key={i}>
              {r.map((c, j) => (
                <span key={j}>
                  {j > 0 && "+ "}
                  <Scrub value={c} min={-4} max={4} px={16} label={`Equation ${i + 1}: number in front of ${NAMES[j]}`} on={(v) => own.set({ A: A.map((s, k) => (k === i ? s.map((d, l) => (l === j ? v : d)) : s)) })} /> <i>{NAMES[j]}</i>
                </span>
              ))}
              <span>
                = <Scrub value={b[i]} min={-9} max={9} px={14} label={`Right side of equation ${i + 1}`} on={(v) => own.set({ b: b.map((d, k) => (k === i ? v : d)) })} />
              </span>
            </p>
          ))}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
          <p>
            {n === 0 ? (
              say("Only *w* = 0 is perpendicular to every column. So there is no test that could fail.")
            ) : (
              <>
                {say(n === 1 ? "Perpendicular to every column is *w* = " : "Perpendicular to every column are ")}
                {and(tests.map((w, i) => <Triple key={i} v={w} />))}
                {n === 1 ? say(", and nothing else but its multiples.") : ", and their combinations."}
              </>
            )}
          </p>
          {tests.map((w, i) => (
            <p key={i} className={values[i] ? "eqs__fails" : "eqs__passes"}>
              <Triple v={w} /> · <Triple v={b} /> = {signed(values[i])}
            </p>
          ))}
          <p className="big">
            {x ? (
              <>
                {n ? (n === 1 ? "The test is passed. " : "All tests are passed. ") : ""}
                {zero.length ? "One solution is " : "The solution is "}(<Ratio v={x[0]} />, <Ratio v={x[1]} />, <Ratio v={x[2]} />).
              </>
            ) : (
              "There is no solution."
            )}
          </p>
          <p>
            {n
              ? `${COUNT[n][0].toUpperCase()}${COUNT[n].slice(1)} independent test${n > 1 ? "s" : ""}, and with 0 on the right side ${COUNT[n]} independent solution${n > 1 ? "s" : ""}: ${n === 1 ? "" : "for example "}`
              : "And with 0 on the right side there is only the solution 0."}
            {and(zero.map((w, i) => <Triple key={i} v={w} />))}
            {n > 0 && `. The rank is ${rank}, and ${rank} + ${n} = 3.`}
          </p>
        </div>
      </div>
    </>
  );
}
