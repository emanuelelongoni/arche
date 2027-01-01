"use client";

import { useRef } from "react";
import { Choose, kept, signed } from "../kit";
import { say } from "../lin-det/parts";
import { OwnTable, Triple } from "../lin-shared/parts";
import { Arrow, Name, Sheet, Tip, type P2 } from "../lin-shared/sheet";

const GIVEN = [
  { name: "the inner product", c: [[1, 0], [0, 1]] },
  { name: "the area", c: [[0, 1], [-1, 0]] },
  { name: "the product of the sums", c: [[1, 1], [1, 1]] },
  { name: "only 0", c: [[0, 0], [0, 0]] },
];
const own = kept<{ c: number[][]; u: P2; v: P2 }>({ c: GIVEN[0].c, u: [2, 1], v: [1, 3] });
const S = 46;

/** A bilinear map of the reader's own on pairs of plane vectors, calculated from the place of the pair. */
export default function OwnBilinear() {
  const svg = useRef<SVGSVGElement>(null);
  const { c, u, v } = own.use();
  const place = u.flatMap((x) => v.map((y) => x * y || 0));
  const f = c.flat().reduce((s, k, i) => s + k * place[i], 0);
  const zero = place.every((x) => !x);
  return (
    <>
      <p>
        Take any four numbers as <i>f</i>(<i>e</i><sub><i>i</i></sub>, <i>e</i><sub><i>j</i></sub>). There is one bilinear map with these values. Or take
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.c.join() === c.join())} on={(i) => own.set({ c: GIVEN[i].c })} label="A bilinear map to begin with" />
      <div className="duo">
        <Sheet svg={svg} s={S} label={`u = (${u.join(", ")}) and v = (${v.join(", ")})`}>
          <Arrow v={u} s={S} kind="a" />
          <Arrow v={v} s={S} kind="b" />
          <Name v={u} s={S}>
            u
          </Name>
          <Name v={v} s={S}>
            v
          </Name>
          <Tip svg={svg} v={u} s={S} kind="a" name="The vector u" on={(u) => own.set({ u })} />
          <Tip svg={svg} v={v} s={S} kind="b" name="The vector v" on={(v) => own.set({ v })} />
        </Sheet>
        <div className="duo__say" aria-live="polite" style={{ "--say": "16em" } as React.CSSProperties}>
          <p>
            <OwnTable of={c} on={(c) => own.set({ c })} min={-5} max={5} name={(i, j) => `The value f(e${i + 1}, e${j + 1})`} />
          </p>
          <p>
            The place of your pair is <Triple v={place} />.
          </p>
          <p className="big">
            {say("*f*(*u*, *v*) = ")}
            {c
              .flat()
              .map((k, i) => ({ k, x: place[i] }))
              .filter(({ k }) => k)
              .map(({ k, x }, i) => `${i ? (k < 0 ? " − " : " + ") : k < 0 ? "−" : ""}${Math.abs(k)}·${x < 0 ? `(${signed(x)})` : x}`)
              .join("") || "0"}
            {c.flat().some((k) => k) && ` = ${signed(f)}`}
          </p>
          <p>
            {zero
              ? "One of the two vectors is 0. Then the place is 0, and so is every bilinear map."
              : say(`From the place the map is linear, with your four numbers as coefficients. For 2*u* and *v* the place is doubled, and the value is ${signed(2 * f)}. For 2*u* and 2*v* both are four times as large, and the value is ${signed(4 * f)}.`)}
          </p>
        </div>
      </div>
    </>
  );
}
