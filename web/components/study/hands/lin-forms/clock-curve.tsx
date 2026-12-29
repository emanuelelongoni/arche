"use client";

import { useState } from "react";
import { Choose, Scrub, signed } from "../kit";
import { say } from "../lin-det/parts";
import { PRIMES, direction, meet, mod, near, points, squares, start, type P2 } from "./conic";
import { own } from "./own-clock";
import "./clock-curve.css";


/** The points of ax² + by² = c on the reader's clock, and the lines through one of them. */
export default function ClockCurve() {
  const now = own.use();
  const s = PRIMES[now.s];
  const { a, b, c } = now;
  const [at, setAt] = useState(1);
  const all = points(a, b, c, s);
  const minus = squares(s).has(mod(-a * b, s));
  const lines = c !== 0;
  const P = start(all, s);
  const k = Math.min(at, s);
  const D = direction(k, s);
  const m = lines ? meet(a, b, s, P, D) : null;
  const key = (p: P2) => p.join();
  const on = new Set(all.map(key));
  const line = new Set(lines ? Array.from({ length: s }, (_, t) => key([mod(P[0] + t * D[0], s), mod(P[1] + t * D[1], s)])) : []);
  const half = (s - 1) / 2;
  const cells = Array.from({ length: s * s }, (_, i): P2 => [mod((i % s) - half, s), mod(half - Math.floor(i / s), s)]);
  const spot = ([x, y]: P2) => `(${signed(near(x, s))}, ${signed(near(y, s))})`;
  const number = (which: "a" | "b" | "c", name: string, low: number) => <Scrub value={now[which]} min={low} max={s - 1} px={18} label={name} on={(n) => own.set({ [which]: n })} />;
  const zeros = minus ? 2 : 0;
  return (
    <>
      <p>
        {number("a", "Coefficient of x squared", 1)} <i>x</i>² + {number("b", "Coefficient of y squared", 1)} <i>y</i>² = {number("c", "Right side", 0)}, on the clock with
      </p>
      <Choose names={PRIMES.map((p) => p)} at={now.s} on={(i) => own.set({ s: i, a: Math.min(a, PRIMES[i] - 1), b: Math.min(b, PRIMES[i] - 1), c: Math.min(c, PRIMES[i] - 1) })} label="Hours" />
      <div className="duo">
        <div className="hours" role="img" aria-label={`${all.length} points on the clock with ${s} hours`} style={{ "--n": s } as React.CSSProperties}>
          {cells.map((p) => (
            <i key={key(p)} data-on={on.has(key(p)) || undefined} data-line={line.has(key(p)) || undefined} data-start={(lines && key(p) === key(P)) || undefined} data-axis={p[0] === 0 || p[1] === 0 || undefined} />
          ))}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
          {c === 0 ? (
            <>
              <p className="big">{all.length === 1 ? "Only the point (0, 0)." : `${all.length} points, on two lines through (0, 0).`}</p>
              <p>With 0 on the right side this is not a circle or an ellipse. {all.length === 1 ? "So there is no direction in which the form is zero." : "The two lines are the directions in which the form is zero."} Take another right side, and draw lines through one of its points.</p>
            </>
          ) : (
            <>
              <p>
                Lines through {spot(P)}. Turn the line: <Scrub value={k} min={0} max={s} px={16} label="Slope of the line" show={(n) => (n === s ? "upright" : `slope ${signed(near(n, s))}`)} on={setAt} />
              </p>
              <p className="big">{m!.second ? `One more point, ${spot(m!.second)}.` : m!.q ? "No other point. This is the tangent." : "No other point. In this direction the form is zero."}</p>
              <p>
                {m!.second
                  ? `There are ${s + 1} lines, and all but ${zeros + 1} of them bring one more point.`
                  : m!.q
                    ? "Its direction is perpendicular to the point, for the product that belongs to the form."
                    : "The term with t² is missing, and only t = 0 is left."}{" "}
                {1} + {s + 1} − 1{zeros ? " − 2" : ""} = {all.length}.
              </p>
              <p>{zeros ? "Two directions are lost, because there are two in which the form is zero." : "On this clock the form is zero in no direction."}</p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
