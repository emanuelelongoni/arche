"use client";

import { useRef } from "react";
import { Choose, kept } from "../kit";
import { Slab, Within, say } from "../lin-det/parts";
import { Arrow, CX, CY, Name, Sheet, Tip, to, type P2 } from "../lin-shared/sheet";
import { LONG } from "./right";

const WAYS = ["the larger coordinate", "the way along streets", "the usual length"];
const LENGTH = [LONG[1], LONG[2], LONG[0]];
const own = kept<{ k: number; v: P2; w: P2 }>({ k: 0, v: [2, 1], w: [-1, 2] });
const S = 38;

/** The rule of the parallelogram for the reader's own sides, in three ways to measure. */
export default function OwnRule() {
  const svg = useRef<SVGSVGElement>(null);
  const { k, v, w } = own.use();
  const N = LENGTH[k];
  const [plus, minus]: P2[] = [[v[0] + w[0], v[1] + w[1]], [v[0] - w[0], v[1] - w[1]]];
  const [a, b, c, d] = [plus, minus, v, w].map(N);
  const [l, r] = [a + b, 2 * c + 2 * d];
  const R = Math.sqrt(c);
  const same: P2[] = k ? [[R, 0], [0, R], [-R, 0], [0, -R]] : [[R, R], [-R, R], [-R, -R], [R, -R]];
  return (
    <>
      <p>Choose how lengths are measured. Then pull the two sides.</p>
      <Choose names={WAYS} at={k} on={(k) => own.set({ k })} label="How to measure" />
      <div className="duo">
        <Sheet svg={svg} s={S} label={`A parallelogram with the sides (${v.join(", ")}) and (${w.join(", ")})`}>
          <Within>
            <Slab v={v} w={w} s={S} kind="c" />
            {k === 2 ? <circle className="same-length" cx={CX} cy={CY} r={R * S} /> : <path className="same-length" d={`M${same.map((x) => to(x, S)).join("L")}Z`} />}
            <path className="perp-line" d={`M${CX} ${CY}L${to(plus, S)}M${to(v, S)}L${to(w, S)}`} />
          </Within>
          <Arrow v={v} s={S} kind="a" />
          <Arrow v={w} s={S} kind="b" />
          <Name v={v} s={S}>
            v
          </Name>
          <Name v={w} s={S}>
            w
          </Name>
          <Tip svg={svg} v={v} s={S} kind="a" name="The side v" most={3} on={(v) => own.set({ v })} />
          <Tip svg={svg} v={w} s={S} kind="b" name="The side w" most={3} on={(w) => own.set({ w })} />
        </Sheet>
        <div className="duo__say" aria-live="polite" style={{ "--say": "14em" } as React.CSSProperties}>
          <p>
            Squares of the diagonals: {a} + {b} = {l}. Squares of the four sides: {c} + {d} + {c} + {d} = {r}.
          </p>
          <p className="big">{l === r ? "This parallelogram obeys the rule." : "This parallelogram breaks the rule."}</p>
          <p>
            {k === 2
              ? "They all do, because this length comes from a product."
              : l === r
                ? "That proves nothing. A single parallelogram that breaks the rule is enough to refute a product. Can you find one?"
                : "So no inner product gives these lengths, whatever happens in other parallelograms."}
          </p>
          <p className="lab">{say(`The thin ${k === 2 ? "circle" : "square"} shows all vectors that are as long as *v*.`)}</p>
        </div>
      </div>
    </>
  );
}
