"use client";

import { useRef } from "react";
import { Choose, kept, signed } from "../kit";
import { q } from "../lin-shared/exact";
import { Combination } from "../lin-shared/parts";
import { Arrow, Name, Sheet, Tip, to } from "../lin-shared/sheet";
import type { P2 } from "./names";
import "./names.css";

const GIVEN: { name: string; w: [P2, P2] }[] = [
  { name: "a slanting net", w: [[2, 1], [-1, 1]] },
  { name: "turned over", w: [[0, 1], [1, 0]] },
  { name: "both on one line", w: [[2, 1], [-2, -1]] },
  { name: "both to 0", w: [[0, 0], [0, 0]] },
];
const own = kept<{ w: [P2, P2] }>({ w: GIVEN[0].w });
const S = 46;
/** The letter F, which is not its own mirror image. */
const LETTER: P2[] = [[0, 0], [0, 2], [1.2, 2], [1.2, 1.6], [0.4, 1.6], [0.4, 1.2], [0.9, 1.2], [0.9, 0.8], [0.4, 0.8], [0.4, 0]];
const pair = ([x, y]: P2) => `(${signed(x)}, ${signed(y)})`;

/** Send the two basis vectors anywhere, and the rest follows (`free`). Afterwards the two images tell what the map loses and what it reaches (`tells`). */
export default function OwnNet({ show = "free" }: { show?: "free" | "tells" }) {
  const { w } = own.use();
  const svg = useRef<SVGSVGElement>(null);
  const send = ([x, y]: P2): P2 => [x * w[0][0] + y * w[1][0], x * w[0][1] + y * w[1][1]];
  const det = w[0][0] * w[1][1] - w[0][1] * w[1][0];
  const zero = !w.flat().some(Boolean);
  // With both images on one line: the way back to 0, in whole numbers.
  const k = w[0][0] || w[1][0] ? 0 : 1;
  const lost: P2 = zero ? [1, 0] : [w[1][k], -w[0][k]];
  const g = ((a: number, b: number) => { while (b) [a, b] = [b, a % b]; return Math.abs(a); })(lost[0], lost[1]) * (lost[0] < 0 ? -1 : 1);
  const back: P2 = [lost[0] / g || 0, lost[1] / g || 0];
  const e = ["(1, 0)", "(0, 1)"];
  // The letter F lies between the two images, so their names stand on the outside.
  const away = (v: P2, u: P2): P2 => (det ? [v[0] - 0.8 * u[0], v[1] - 0.8 * u[1]] : v);
  return (
    <>
      <p>
        {show === "free" ? "Send (1, 0) and (0, 1) wherever you like: pull the two tips. Or begin with" : "Your two images are still here. What do they tell?"}
      </p>
      <Choose names={GIVEN.map((o) => o.name)} at={GIVEN.findIndex((o) => o.w.join(";") === w.join(";"))} on={(i) => own.set({ w: GIVEN[i].w })} label="A map to begin with" />
      <div className="duo">
        <Sheet svg={svg} s={S} net={zero ? null : det ? w : w[0].some(Boolean) ? [w[0], w[0]] : [w[1], w[1]]} label={`(1, 0) goes to ${pair(w[0])}, and (0, 1) to ${pair(w[1])}`}>
          <path d={`M${LETTER.map((p) => to(send(p), S)).join("L")}Z`} className="letter" />
          <Arrow v={w[0]} s={S} kind="a" />
          <Arrow v={w[1]} s={S} kind="b" />
          <Name v={w[0]} s={S} off={42} side={away(w[0], w[1])}>
            T(1, 0)
          </Name>
          {!(zero || w[0].join() === w[1].join()) && (
            <Name v={w[1]} s={S} off={42} side={away(w[1], w[0])}>
              T(0, 1)
            </Name>
          )}
          <Tip svg={svg} v={w[0]} s={S} kind="a" name="Where (1, 0) goes" on={(v) => own.set({ w: [v, w[1]] })} />
          <Tip svg={svg} v={w[1]} s={S} kind="b" name="Where (0, 1) goes" on={(v) => own.set({ w: [w[0], v] })} />
        </Sheet>
        <div className="duo__say" aria-live="polite" style={{ "--say": "12em" } as React.CSSProperties}>
          {show === "free" ? (
            <>
              <p className="big">
                <i>T</i>(<i>x</i>, <i>y</i>) = (<Combination of={[{ c: q(w[0][0]), v: <i>x</i> }, { c: q(w[1][0]), v: <i>y</i> }]} />, <Combination of={[{ c: q(w[0][1]), v: <i>x</i> }, { c: q(w[1][1]), v: <i>y</i> }]} />)
              </p>
              <p>
                You have chosen two vectors, and nothing else was left to choose. For example (3, −2) goes to 3 · {pair(w[0])} − 2 · {pair(w[1])} = {pair(send([3, -2]))}.
              </p>
              <p>{zero ? "This choice is allowed as well. It is the map that sends everything to 0." : det ? "The letter F has gone along with the net." : "This choice is allowed as well. The net has fallen together into one line, and the letter F with it."}</p>
            </>
          ) : (
            <>
              <p className="big">{det ? "Independent, and they span the plane." : zero ? "Dependent, and they reach only 0." : "Dependent, and they reach only a line."}</p>
              {det ? (
                <p>So your map is injective and surjective. It loses nothing, and it reaches every vector.</p>
              ) : (
                <>
                  <p>
                    <Combination of={back.map((c, i) => ({ c: q(c), v: <>T{e[i]}</> }))} /> = 0. So your map sends {pair(back)} to 0, and it is not injective.
                  </p>
                  <p>{zero ? "Nothing but 0 is reached." : "No vector beside the line is reached."} So it is not surjective.</p>
                </>
              )}
            </>
          )}
        </div>
      </div>
    </>
  );
}
