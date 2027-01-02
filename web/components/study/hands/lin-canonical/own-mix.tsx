"use client";

import { useRef } from "react";
import { Choose, Grip, kept } from "../kit";
import { clamp } from "../numbers";
import { say } from "../lin-det/parts";
import { OwnTable } from "../lin-shared/parts";
import { short } from "../lin-svd/short";
import "./own-mix.css";

const GIVEN = [
  { name: "neither X nor Y", X: [[1, 0], [0, 0]], Y: [[0, 0], [0, 1]] },
  { name: "two bad numbers", X: [[2, 1], [1, 0]], Y: [[1, 0], [0, 1]] },
  { name: "P has no inverse", X: [[1, 0], [0, 1]], Y: [[0, -1], [1, 0]] },
  { name: "Y = X", X: [[1, 2], [2, 4]], Y: [[1, 2], [2, 4]] },
];
const own = kept({ X: GIVEN[1].X, Y: GIVEN[1].Y, r: 1 });
const det = ([[a, b], [c, d]]: number[][]) => a * d - b * c || 0;
const [L, R, MID, H] = [30, 450, 150, 120];

/** P = X + iY with the reader's own X and Y: det(X + rY) as a function of the real number r. */
export default function OwnMix() {
  const svg = useRef<SVGSVGElement>(null);
  const { X, Y, r } = own.use();
  const [c0, c2] = [det(X), det(Y)];
  const c1 = X[0][0] * Y[1][1] + Y[0][0] * X[1][1] - X[0][1] * Y[1][0] - Y[0][1] * X[1][0] || 0;
  const f = (x: number) => c0 + c1 * x + c2 * x * x;
  // The real roots from −4 to 4, and the turning point: the curve is drawn through them, and the point can land on a root.
  const bend = c2 ? -c1 / (2 * c2) : NaN;
  const wide = Math.sqrt(c1 * c1 - 4 * c0 * c2) / (2 * Math.abs(c2));
  const roots = (c2 ? [bend - wide, bend + wide] : c1 ? [-c0 / c1] : []).filter((x) => Math.abs(x) <= 4);
  const xs = [...Array.from({ length: 81 }, (_, i) => i / 10 - 4), ...roots, ...(Math.abs(bend) <= 4 ? [bend] : [])].sort((x, y) => x - y);
  const top = Math.max(1, ...xs.map((x) => Math.abs(f(x))));
  const at = (x: number) => L + ((x + 4) / 8) * (R - L);
  const up = (y: number) => MID - (y / top) * H;
  const put = (x: number) => {
    const step = clamp(Math.round(x * 20) / 20, -4, 4) || 0;
    own.set({ r: roots.filter((q) => Math.abs(q - step) <= 0.025).sort((p, q) => Math.abs(p - x) - Math.abs(q - x))[0] ?? step });
  };
  const zero = Math.abs(f(r)) < 1e-9;
  const whole = Math.abs(r * 20 - Math.round(r * 20)) < 1e-9;
  const never = !c0 && !c1 && !c2;
  const P = c0 - c2 || c1;
  return (
    <>
      <p>
        <i>P</i> = <OwnTable of={X} on={(X) => own.set({ X })} min={-4} max={4} name={(i, j) => `X, row ${i + 1}, column ${j + 1}`} /> + <i>i</i> <OwnTable of={Y} on={(Y) => own.set({ Y })} min={-4} max={4} name={(i, j) => `Y, row ${i + 1}, column ${j + 1}`} />. Pull the point to another <i>r</i>. Or take
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => JSON.stringify([g.X, g.Y]) === JSON.stringify([X, Y]))} on={(i) => own.set({ X: GIVEN[i].X, Y: GIVEN[i].Y })} label="Two matrices to begin with" />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 480 300" className="art" role="group" aria-label="The determinant of X + rY for the real numbers r from −4 to 4">
          <path className="axis" d={`M${L} ${MID}H${R}M${at(0)} 10V290`} />
          {[-4, -2, 2, 4].map((x) => (
            <text key={x} className="mix__at" x={at(x)} y={f(x) > 0 ? MID + 22 : MID - 9}>
              {x < 0 ? `−${-x}` : x}
            </text>
          ))}
          <svg x={0} y={0} width={480} height={300} viewBox="0 0 480 300" overflow="hidden">
            <path className="mix__curve" d={`M${xs.map((x) => `${at(x).toFixed(1)} ${up(f(x)).toFixed(1)}`).join("L")}`} />
          </svg>
          <path className="mix__down" d={`M${at(r).toFixed(1)} ${MID}V${up(f(r)).toFixed(1)}`} />
          <Grip svg={svg} x={+at(r).toFixed(1)} y={+up(f(r)).toFixed(1)} now={r} min={-4} max={4} kind={zero ? "b" : "a"} label="The number r" move={(x) => put(((x - L) / (R - L)) * 8 - 4)} nudge={(d) => put(r + d / 20)} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
          <p>{say(`For ${zero && !whole ? `the root *r* ≈ ${short(r, 4)}` : `*r* ${whole ? "=" : "≈"} ${short(r)}`} the determinant of *X* + *rY* is ${short(f(r), 4)}.`)}</p>
          <p className="big">{zero ? say("This *r* will not do.") : say("*X* + *rY* is invertible.")}</p>
          <p>
            {never
              ? say("The determinant is 0 for every *r*. Then it is 0 at *i* as well, so *P* has no inverse either, and the theorem says nothing.")
              : !P
                ? say("*P* has no inverse, since the determinant is 0 at *i*. The theorem says nothing, and yet every real *r* will do.")
                : say(`*P* has an inverse. So the determinant is not 0 for every *r*. ${c2 ? "It has at most two real roots." : c1 ? "It has exactly one root." : "Here it is even a constant that is not 0."}`)}
          </p>
        </div>
      </div>
    </>
  );
}
