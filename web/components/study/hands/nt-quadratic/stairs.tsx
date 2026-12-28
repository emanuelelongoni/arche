"use client";

import { Choose, kept, signed } from "../kit";
import { Coefficient, at, form } from "./parts";
import { climb, descend, fails, free } from "./symbol";
import "../nt-division/division.css";
import "./quadratic.css";

const own = kept({ a: 17, b: 43 });
const GIVEN = [
  { name: "17 and 43", a: 17, b: 43 },
  { name: "31 and 45", a: 31, b: 45 },
  { name: "5 and 58", a: 5, b: 58 },
  { name: "−1 and −10", a: -1, b: -10 },
];
/** t² − a, with the sign of a. */
const minus = (t: number, a: number) => `${t}² ${a < 0 ? "+" : "−"} ${Math.abs(a)}`;

/** Legendre's stairs for a and b of the reader's own: the way down (`down`), and with `up` a solution of every equation on the way back. */
export default function Stairs({ show = "down" }: { show?: "down" | "up" }) {
  const { a, b } = own.use();
  const w = descend(a, b);
  const up = show === "up" && w.end === "square" ? climb(w.steps) : null;
  const bad = fails(a, b);
  const cut = [a, b].filter((v) => free(v) !== v);
  const [x, y, z] = up?.length ? [up[0].x, up[0].y, up[0].z] : [0, 0, 0];
  return (
    <>
      <p>
        Your equation is <i>z</i>² = <Coefficient value={a} max={60} label="The coefficient a" on={(a) => own.set({ a })} /> · <i>x</i>² + <Coefficient value={b} max={60} label="The coefficient b" on={(b) => own.set({ b })} /> · <i>y</i>².
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.a === a && g.b === b)} on={(i) => own.set({ a: GIVEN[i].a, b: GIVEN[i].b })} label="An equation to begin with" />
      <div className="duo">
        <div className="nt-steps nt-keep" style={{ "--keep": show === "up" ? "19em" : "18.5em" } as React.CSSProperties}>
          {w.steps.map((s, i) => (
            <div key={i}>
              <i>z</i>² = {form(s.a, s.b)}
              {up && (
                <span className="nt-solved">
                  z = {up[i].z}, x = {up[i].x}, y = {up[i].y}
                </span>
              )}
              <small>
                {minus(s.t, s.a)} = {signed(s.b)} · {s.over < 0 ? `(${signed(s.over)})` : s.over}
                {s.s > 1 && `, and ${signed(s.over)} = ${s.s}² · ${s.next < 0 ? `(${signed(s.next)})` : s.next}`}
              </small>
            </div>
          ))}
          <div data-end="">
            <i>z</i>² = {form(w.a, w.b)}
            {up && <span className="nt-solved">z = 1, {!w.steps.length && w.a === 1 ? "x = 1, y = 0" : "x = 0, y = 1"}</span>}
            <small>{w.end === "square" ? "one of the numbers is a square" : w.end === "negative" ? "both numbers are −1" : `${signed(w.a)} is not a square modulo ${w.at}`}</small>
          </div>
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "16em" } as React.CSSProperties}>
          {w.end === "square" ? (
            up ? (
              <>
                <p className="big">Down to a square, and up again.</p>
                <p>
                  Each equation has got a solution from the one below it. {w.steps.length ? <>At the top {z}² = {signed(w.steps[0].a)} · {x}² {w.steps[0].b < 0 ? "−" : "+"} {Math.abs(w.steps[0].b)} · {y}².</> : "Here one number is a square from the beginning."}
                </p>
                <p>{w.steps.length > 1 ? "No step needed luck. Only the numbers t have to be found, and each is at most half of the larger coefficient." : "Take larger numbers, and there will be more steps."}</p>
              </>
            ) : (
              <>
                <p className="big">Down to a square.</p>
                <p>{w.steps.length ? `After ${w.steps.length === 1 ? "one step" : `${w.steps.length} steps`} a solution can be seen. So your equation has a solution too, although you do not know it yet.` : "Here nothing has to be done: one of the numbers is a square, up to square factors."}</p>
                <p>If one goes on with two numbers that are not squares, the larger one becomes smaller in every step.</p>
              </>
            )
          ) : (
            <>
              <p className="big">{w.end === "negative" ? "Down to −1 and −1." : `No step from here.`}</p>
              <p>
                {w.end === "negative"
                  ? "The real numbers forbid the last equation, and so they forbid yours."
                  : `There is no t with t² − ${w.a < 0 ? `(${signed(w.a)})` : w.a} divisible by ${Math.abs(w.b)}. So the last equation fails at ${w.at}.`}{" "}
                Your equation fails at {bad.map(at).join(", ").replace(/, ([^,]*)$/, " and $1")}, and it has only the solution zero.
              </p>
            </>
          )}
          {cut.length > 0 && <p>Square factors were taken out first: {cut.map((v) => `${signed(v)} became ${signed(free(v))}`).join(", ")}.</p>}
        </div>
      </div>
    </>
  );
}
