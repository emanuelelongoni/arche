"use client";

import { useRef, useState } from "react";
import { Choose, Scrub, signed } from "../kit";
import { Combination } from "../lin-shared/parts";
import { CX, CY, Sheet, Tip, type P2 } from "../lin-shared/sheet";
import { Within } from "./parts";
import { differences, through, value } from "./through";

const GIVEN: { name: string; p: P2[] }[] = [
  { name: "three points", p: [[-2, 1], [0, -1], [3, 2]] },
  { name: "on one line", p: [[-2, -2], [0, -1], [2, 0]] },
  { name: "one above the other", p: [[-2, 1], [2, -1], [2, 2]] },
  { name: "four points", p: [[-3, -2], [-1, 2], [1, -1], [3, 2]] },
];
const MORE: P2[] = [[-3, 1], [-1, 0], [1, 2], [2, -1], [4, 1]];
const S = 46;

/** Points of the reader's own, the product of the differences, and the one polynomial through them. */
export default function OwnPoints() {
  const svg = useRef<SVGSVGElement>(null);
  const [p, set] = useState(GIVEN[0].p);
  const c = through(p);
  const d = differences(p);
  const n = p.length;
  const degree = c ? c.findLastIndex((x) => x[0]) : -1;
  const size = (k: number) => {
    const out = p.slice(0, k);
    while (out.length < k) out.push(MORE.find((m) => !out.some((o) => o[0] === m[0])) ?? MORE[0]);
    set(out);
  };
  const xs = Array.from({ length: 157 }, (_, i) => (i - 78) / 15);
  const twins = p.flatMap((a, i) => p.slice(i + 1).flatMap((b, k) => (a[0] === b[0] ? [[i, i + 1 + k]] : [])))[0];
  return (
    <>
      <p>
        <Scrub value={n} min={1} max={5} px={26} label="How many points" on={size} /> {n === 1 ? "point" : "points"}. Pull them. Or begin with
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.p.join(";") === p.join(";"))} on={(i) => set(GIVEN[i].p)} label="Points to begin with" />
      <div className="duo">
        <Sheet svg={svg} s={S} label={`The points ${p.map((x) => `(${x})`).join(", ")}${c ? " and the polynomial through them" : ""}`}>
          <Within>{c && <path className="hop hop-a" style={{ strokeWidth: 3 }} d={`M${xs.map((x) => `${(CX + x * S).toFixed(1)} ${(CY - Math.max(-20, Math.min(20, value(c, x))) * S).toFixed(1)}`).join("L")}`} />}</Within>
          {p.map((x, i) => (
            <text key={i} x={CX + x[0] * S + 20} y={CY - x[1] * S + (i % 2 ? -12 : 24)} className="cap">
              {i + 1}
            </text>
          ))}
          {p.map((x, i) => (
            <Tip key={i} svg={svg} v={x} s={S} kind="b" name={`Point ${i + 1}`} on={(to) => set(p.map((o, k) => (k === i ? to : o)))} />
          ))}
        </Sheet>
        <div className="duo__say" aria-live="polite" style={{ "--say": "14em" } as React.CSSProperties}>
          <p>
            {n === 1 ? (
              <>The matrix of powers has the one entry 1, and no difference is left to multiply.</>
            ) : (
              <>
                The product of the differences <i>x</i>
                <sub>j</sub> − <i>x</i>
                <sub>i</sub> is {d.map((x) => (x < 0 ? `(${signed(x)})` : x)).join(" · ")}
                {n > 2 && ` = ${signed(d.reduce((s, x) => s * x, 1) || 0)}`}.
              </>
            )}
          </p>
          <p className="big">{c ? (n === 1 ? "One polynomial, a constant one." : `So there is exactly one polynomial of degree less than ${n}.`) : "The determinant is 0."}</p>
          {c ? (
            <p>
              It is <Combination of={c.map((k, j) => ({ c: k, v: j === 0 ? undefined : <><i>X</i>{j > 1 && <sup>{j}</sup>}</> }))} />
              {degree < n - 1 && n > 1 ? (degree < 0 ? ", the polynomial 0" : `. Its degree is only ${degree}, for the points lie well`) : ""}.
            </p>
          ) : (
            <p>
              Points {twins[0] + 1} and {twins[1] + 1} have the same <i>x</i>.{" "}
              {p.every((a) => p.every((b) => a[0] !== b[0] || a[1] === b[1])) ? "They are one and the same point, so one condition is missing, and there are many such polynomials." : "No polynomial has two values at one place."}
            </p>
          )}
        </div>
      </div>
    </>
  );
}
