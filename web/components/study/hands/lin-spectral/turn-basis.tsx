"use client";

import { useRef } from "react";
import { Choose, Grip, Scrub, kept } from "../kit";
import { dec } from "../numbers";
import { Within, say } from "../lin-det/parts";
import { Arrow, CX, CY, Name, Sheet, type P2 } from "../lin-shared/sheet";
import { short as n } from "../lin-svd/short";
import { send, unit, type Map2 } from "../lin-svd/plane";
import { triangles, turned } from "./plane2";
import "../lin-svd/own-map.css";

const GIVEN: { name: string; m: Map2 }[] = [
  { name: "the example", m: { a: 3, b: -1, c: 1, d: 1 } },
  { name: "two eigenvalues", m: { a: 1, b: 2, c: 0, d: 3 } },
  { name: "a symmetric one", m: { a: 2, b: 1, c: 1, d: 1 } },
  { name: "a quarter turn", m: { a: 0, b: -1, c: 1, d: 0 } },
];
const own = kept({ m: GIVEN[0].m, at: 15 });
const S = 60;
const KEYS: [keyof Map2, string][] = [["a", "row 1, column 1"], ["b", "row 1, column 2"], ["c", "row 2, column 1"], ["d", "row 2, column 2"]];

/** The matrix of the reader's own operator in an orthonormal basis that they turn, until a triangle appears. */
export default function TurnBasis() {
  const svg = useRef<SVGSVGElement>(null);
  const { m, at } = own.use();
  const found = triangles(m);
  const turn = (to: number) => {
    // A degree is a step, but the exact place of a triangle lies in between.
    const t = ((to % 360) + 360) % 360;
    const near = found?.flatMap((a) => [a, a + 180, a + 360]).find((a) => Math.abs(a - t) < 1.2);
    own.set({ at: near ?? Math.round(t) % 360 });
  };
  const [e, f] = [unit(at) as P2, unit(at + 90) as P2];
  const b = turned(m, at);
  const flat = Math.abs(b.c) < 1e-9;
  const line = flat && Math.abs(b.b) < 1e-9;
  const two: P2 = [e[0] * 1.8, e[1] * 1.8];
  return (
    <>
      <p>Turn the basis. Can you make the entry below the diagonal 0? You may change the operator too, or take</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => KEYS.every(([k]) => g.m[k] === m[k]))} on={(i) => own.set({ m: GIVEN[i].m })} label="An operator to begin with" />
      <div className="duo">
        <Sheet svg={svg} s={S} label={`An orthonormal basis, turned by ${dec(at, 0)} degrees`}>
          <Within>
            <path className="guide" d={`M${CX - 9 * e[0] * S} ${CY + 9 * e[1] * S}L${CX + 9 * e[0] * S} ${CY - 9 * e[1] * S}`} />
          </Within>
          <Arrow v={send(m, e) as P2} s={S} kind="a" thin />
          <Arrow v={e} s={S} kind="a" />
          <Arrow v={f} s={S} kind="b" />
          <Name v={[e[0] * 1.05, e[1] * 1.05]} s={S} off={14}>
            e₁
          </Name>
          <Name v={f} s={S}>
            e₂
          </Name>
          <Grip svg={svg} x={CX + two[0] * S} y={CY - two[1] * S} now={Math.round(at)} min={0} max={360} kind="a" label="Turn the basis" move={(x, y) => turn((Math.atan2(CY - y, x - CX) * 180) / Math.PI)} nudge={(d) => turn(Math.round(at) + d * 2)} />
        </Sheet>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
          <p>
            <i>T</i> ={" "}
            <span className="mat">
              {KEYS.map(([k, where]) => (
                <Scrub key={k} value={m[k]} min={-3} max={3} px={18} label={`Entry of T in ${where}`} on={(v) => own.set({ m: { ...m, [k]: v } })} />
              ))}
            </span>{" "}
            &ensp; in your basis&ensp;
            <span className="mat">
              {[b.a, b.b, b.c, b.d].map((x, i) => (
                <span key={i}>{n(x)}</span>
              ))}
            </span>
          </p>
          <p className="big">{line ? "A diagonal. Both arrows are eigenvectors." : flat ? say("A triangle. *e*₁ is an eigenvector.") : say("Not yet: *Te*₁ leaves the line of *e*₁.")}</p>
          <p>
            {found === null
              ? "This operator is a multiple of 1, and has the same matrix in every basis."
              : !found.length
                ? "And it will not work with real vectors. This operator has no real eigenvector. In ℂ² there is a triangle for it too."
                : flat && !line
                  ? say(`The entry above the diagonal is ${n(b.b)}. No turning makes it 0: the difference of the two entries beside the diagonal is ${n(m.b - m.c)} in every basis that is a turn of the first one.`)
                  : line
                    ? "The matrix is symmetric in one orthonormal basis, and so in all of them. When one entry beside the diagonal is 0, the other is too."
                    : `The difference of the two entries beside the diagonal is ${n(b.b - b.c)}. Watch it while you turn.`}
          </p>
        </div>
      </div>
    </>
  );
}
