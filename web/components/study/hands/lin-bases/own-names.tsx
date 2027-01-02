"use client";

import { useRef } from "react";
import { Choose, Scrub, kept } from "../kit";
import { q, type Q } from "../lin-shared/exact";
import { Combination, Ratio, and } from "../lin-shared/parts";
import { Arrow, Name, Sheet, Tip } from "../lin-shared/sheet";
import { inWholes, nameOf, relations, superfluous, type P2 } from "./names";

const GIVEN: { name: string; b: P2[] }[] = [
  { name: "two that lean", b: [[1, 1], [1, -1]] },
  { name: "two on one line", b: [[1, 1], [2, 2]] },
  { name: "three", b: [[1, 0], [0, 1], [2, 1]] },
  { name: "with a zero", b: [[2, 1], [0, 0]] },
];
/** The reader's own family in the plane, and the vector that is to have a name. */
const own = kept<{ b: P2[]; v: P2 }>({ b: GIVEN[0].b, v: [3, 1] });
const S = 46;
const B = ({ i }: { i: number }) => (
  <i>
    b<sub>{i + 1}</sub>
  </i>
);
const said = (c: Q[]) => <Combination of={c.map((n, i) => ({ c: n, v: <B i={i} /> }))} />;

/** A family of the reader's own: the names that it gives to a vector (`names`), and which of its members are not needed (`needed`). */
export default function OwnNames({ show = "names" }: { show?: "names" | "needed" }) {
  const { b, v } = own.use();
  const svg = useRef<SVGSVGElement>(null);
  const [name, zero] = [nameOf(b, v), relations(b)];
  const spans = !!nameOf(b, [1, 0]) && !!nameOf(b, [0, 1]);
  const spare = superfluous(b);
  const lasting = b.map((_, i) => i).filter((i) => !spare.includes(i));
  const put = (i: number, to: P2) => own.set({ b: b.map((o, k) => (k === i ? to : o)) });
  const size = (n: number) => own.set({ b: Array.from({ length: n }, (_, i) => b[i] ?? ([[1, 0], [0, 1], [2, 1]] as P2[])[i]) });
  const r = zero[0] && inWholes(zero[0]);
  // The way to v, one member after the other.
  const way: P2[] = [[0, 0]];
  name?.forEach((c, i) => {
    const [x, y] = way.at(-1)!;
    way.push([x + (c[0] / c[1]) * b[i][0], y + (c[0] / c[1]) * b[i][1]]);
  });
  return (
    <>
      <p>
        {show === "names" ? "A family of" : "Your family has"} <Scrub value={b.length} min={0} max={3} px={26} label="Size of the family" on={size} /> {b.length === 1 ? "vector" : "vectors"}. Pull the tips{show === "names" && <>, and pull <i>v</i></>}. Or begin with
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.b.join(";") === b.join(";"))} on={(i) => own.set({ b: GIVEN[i].b })} label="A family to begin with" />
      <div className="duo">
        <Sheet svg={svg} s={S} net={b.length === 2 && b.every((x) => x.some(Boolean)) ? [b[0], b[1]] : null} label={`The family ${b.map((x) => `(${x.join(", ")})`).join(", ") || "without members"}`}>
          {show === "names" && name && way.slice(1).map((p, i) => <Arrow key={i} v={p} from={way[i]} s={S} kind="a" thin />)}
          {b.map((x, i) => (
            <g key={i} style={show === "needed" && spare.includes(i) ? { opacity: 0.55 } : undefined}>
              <Arrow v={x} s={S} kind="a" />
              <Name v={x} s={S}>
                b{"₁₂₃"[i]}
              </Name>
            </g>
          ))}
          {show === "names" && (
            <Name v={v} s={S}>
              v
            </Name>
          )}
          {b.map((x, i) => (
            <Tip key={i} svg={svg} v={x} s={S} kind="a" name={`The vector b${i + 1}`} on={(to) => put(i, to)} />
          ))}
          {show === "names" && <Tip svg={svg} v={v} s={S} kind="b" name="The vector v" on={(to) => own.set({ v: to })} />}
        </Sheet>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          {show === "names" ? (
            <>
              <p className="big">{!name ? "This v has no name." : r ? "This v has many names." : "This v has exactly one name."}</p>
              {name && (
                <p>
                  <i>v</i> = {said(name)}
                  {r && (
                    <>
                      . But 0 has a name too in which not all numbers are 0: {said(r.map((n) => q(n)))} = 0. Add it as often as you like, and <i>v</i> = {said(name.map((c, i) => q(c[0] + r[i] * c[1], c[1])))} as well
                    </>
                  )}
                  .
                </p>
              )}
              <p>
                {spans && !r
                  ? "Every vector of the plane has exactly one name. This is a basis."
                  : spans
                    ? "Every vector has a name, but none has only one. Not a basis."
                    : r
                      ? `Some vectors have no name, and the others have many. Not a basis.`
                      : "No vector has two names, but some have none. Not a basis."}
              </p>
            </>
          ) : (
            <>
              <p className="big">{r ? <>{and(spare.map((i) => <B key={i} i={i} />))} can be reached from the others.</> : "Every member is needed."}</p>
              {r ? (
                <>
                  <p>
                    {said(r.map((n) => q(n)))} = 0{zero.length > 1 && <> and {said(inWholes(zero[1]).map((n) => q(n)))} = 0</>}. {r.some((n) => Math.abs(n) > 1) ? "Divide by one of the numbers that are not 0." : "Take one of the terms to the other side."}
                  </p>
                  {lasting.length > 0 && (
                    <p>
                      {and(lasting.map((i) => <B key={i} i={i} />))} {lasting.length === 1 ? "occurs" : "occur"} in no relation, and {lasting.length === 1 ? "is" : "are"} no combination of the others.
                    </p>
                  )}
                </>
              ) : (
                <p>{b.length ? "The only name of 0 is the one with zeros alone. The family is independent." : "The empty family has no member that could be left out. It is independent, too."}</p>
              )}
            </>
          )}
        </div>
      </div>
    </>
  );
}
