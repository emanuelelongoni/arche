"use client";

import { useRef } from "react";
import { Choose, kept } from "../kit";
import { short } from "../lin-svd/short";
import { Arrow, Name, Sheet, Tip, type P2 } from "../lin-shared/sheet";
import { say } from "./said";

const l = (v: P2) => Math.hypot(...v);
const RULES: { name: string; f: (u: P2, v: P2) => number; good?: true }[] = [
  { name: "product of the lengths", f: (u, v) => l(u) * l(v) },
  { name: "area with a sign", f: (u, v) => u[0] * v[1] - u[1] * v[0], good: true },
  { name: "area without a sign", f: (u, v) => Math.abs(u[0] * v[1] - u[1] * v[0]) },
  { name: "inner product plus 1", f: (u, v) => u[0] * v[0] + u[1] * v[1] + 1 },
];
const own = kept<{ r: number; u: P2; w: P2; v: P2 }>({ r: 0, u: [2, 1], w: [-1, 2], v: [1, -2] });
const S = 46;

/** A rule for u ⊗ v, tested with a sum: two ways to write one tensor must give one value. */
export default function OwnRule() {
  const svg = useRef<SVGSVGElement>(null);
  const { r, u, w, v } = own.use();
  const { f, good } = RULES[r];
  const both: P2 = [u[0] + w[0], u[1] + w[1]];
  const [one, two] = [f(both, v), f(u, v) + f(w, v)];
  const same = Math.abs(one - two) < 1e-9;
  return (
    <>
      <p>
        {say("Choose what a map on tensors shall do with *u* ⊗ *v*, and pull the vectors. The tensor (*u* + *u*′) ⊗ *v* can also be written as *u* ⊗ *v* + *u*′ ⊗ *v*, and it can have only one value.")}
      </p>
      <Choose names={RULES.map((x) => x.name)} at={r} on={(r) => own.set({ r })} label="A rule" />
      <div className="duo">
        <Sheet svg={svg} s={S} label="The vectors u, u′ and v, and the sum of the first two">
          <Arrow v={both} s={S} kind="c" thin />
          <Arrow v={u} s={S} kind="a" />
          <Arrow v={w} s={S} kind="a" />
          <Arrow v={v} s={S} kind="b" />
          <Name v={u} s={S}>
            u
          </Name>
          <Name v={w} s={S}>
            u′
          </Name>
          <Name v={v} s={S}>
            v
          </Name>
          {Math.hypot(both[0] - u[0], both[1] - u[1]) > 0.1 && Math.hypot(both[0] - w[0], both[1] - w[1]) > 0.1 && Math.abs(both[1]) < 5 && Math.abs(both[0]) < 5 && (
            <Name v={both} s={S} off={34}>
              u + u′
            </Name>
          )}
          <Tip svg={svg} v={v} s={S} kind="b" name="The vector v" most={3} on={(v) => own.set({ v })} />
          <Tip svg={svg} v={w} s={S} kind="a" name="The vector u′" most={3} on={(w) => own.set({ w })} />
          <Tip svg={svg} v={u} s={S} kind="a" name="The vector u" most={3} on={(u) => own.set({ u })} />
        </Sheet>
        <div className="duo__say" aria-live="polite" style={{ "--say": "14em" } as React.CSSProperties}>
          <p>{say(`For *u* + *u*′ and *v* the rule gives ${short(one)}. For *u* and *v* it gives ${short(f(u, v))}, and for *u*′ and *v* it gives ${short(f(w, v))}, together ${short(two)}.`)}</p>
          <p className="big">{good ? "The two values agree, always." : same ? "Here they agree." : "One tensor, two values."}</p>
          <p>
            {good
              ? say("This rule is linear in *u*, and in *v* too. So there is exactly one linear map with these values.")
              : same
                ? "But this rule is not bilinear, and for other vectors the values differ. Look for some."
                : say("So no linear map on tensors follows this rule. For it to exist, the rule must be linear in each of the two vectors.")}
          </p>
        </div>
      </div>
    </>
  );
}
