"use client";

import { useRef } from "react";
import { Choose, Scrub, kept, signed } from "../kit";
import { say } from "../lin-det/parts";
import { Triple } from "../lin-shared/parts";
import { Arrow, Name, Sheet, Tip, type P2 } from "../lin-shared/sheet";
import { send, type Map2 } from "../lin-svd/plane";
import "../lin-svd/own-map.css";
import { flip, normal } from "./plane2";

const GIVEN: { name: string; m: Map2 }[] = [
  { name: "a shear", m: { a: 1, b: 2, c: 0, d: 1 } },
  { name: "a quarter turn", m: { a: 0, b: -1, c: 1, d: 0 } },
  { name: "a symmetric one", m: { a: 2, b: 1, c: 1, d: 0 } },
  { name: "a turn and a stretch", m: { a: 1, b: 2, c: -2, d: 1 } },
];
const own = kept<{ m: Map2; v: P2; w: P2 }>({ m: GIVEN[0].m, v: [2, 1], w: [2, -1] });
const S = 34;
const KEYS: [keyof Map2, string][] = [["a", "row 1, column 1"], ["b", "row 1, column 2"], ["c", "row 2, column 1"], ["d", "row 2, column 2"]];
const dot = (v: P2, w: P2) => v[0] * w[0] + v[1] * w[1] || 0;
const clean = (v: number[]) => v.map((x) => x || 0) as P2;

/** An operator of the reader's own and its adjoint: the two equal products (`move`), or the lengths of Tv and T*v (`lengths`). */
export default function OtherSide({ show = "move" }: { show?: "move" | "lengths" }) {
  const svg = useRef<SVGSVGElement>(null);
  const { m, v, w } = own.use();
  const t = flip(m);
  const lengths = show === "lengths";
  const [x, y] = [clean(send(m, v)), clean(send(t, lengths ? v : w))];
  const even = normal(m);
  const [l, k] = [dot(x, x), dot(y, y)];
  const [row, column] = [m.a * m.a + m.b * m.b, m.a * m.a + m.c * m.c];
  const same = m.b === m.c;
  return (
    <>
      <p>{say(lengths ? "Pull *v*, and change the entries of *T*. Or take" : "Pull *v* and *w*, and change the entries of *T*. Or take")}</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => KEYS.every(([e]) => g.m[e] === m[e]))} on={(i) => own.set({ m: GIVEN[i].m })} label="An operator to begin with" />
      <div className="duo">
        <Sheet svg={svg} s={S} label={`Tv = (${x.join(", ")}) and T*${lengths ? "v" : "w"} = (${y.join(", ")})`}>
          <Arrow v={x} s={S} kind="a" thin />
          <Arrow v={y} s={S} kind="b" thin />
          <Arrow v={v} s={S} kind={lengths ? "c" : "a"} />
          {!lengths && <Arrow v={w} s={S} kind="b" />}
          {Math.max(...x.map(Math.abs)) < 6 && (
            <Name v={x} s={S}>
              Tv
            </Name>
          )}
          {Math.max(...y.map(Math.abs)) < 6 && (x.join() !== y.join() || !lengths) && (
            <Name v={y} s={S}>
              {lengths ? "T*v" : "T*w"}
            </Name>
          )}
          <Name v={v} s={S}>
            v
          </Name>
          {!lengths && (
            <Name v={w} s={S}>
              w
            </Name>
          )}
          {!lengths && <Tip svg={svg} v={w} s={S} kind="b" name="The vector w" most={3} on={(w) => own.set({ w })} />}
          <Tip svg={svg} v={v} s={S} kind="a" name="The vector v" most={3} on={(v) => own.set({ v })} />
        </Sheet>
        <div className="duo__say" aria-live="polite" style={{ "--say": "16em" } as React.CSSProperties}>
          <p>
            <i>T</i> ={" "}
            <span className="mat">
              {KEYS.map(([e, at]) => (
                <Scrub key={e} value={m[e]} min={-3} max={3} px={18} label={`Entry of T in ${at}`} on={(n) => own.set({ m: { ...m, [e]: n } })} />
              ))}
            </span>{" "}
            &ensp; <i>T</i>* ={" "}
            <span className="mat">
              {KEYS.map(([e]) => (
                <span key={e}>{signed(t[e])}</span>
              ))}
            </span>
          </p>
          {lengths ? (
            <>
              <p className="big">{say(l === k ? `Equally long: ‖*Tv*‖² = ‖*T*\u2217*v*‖² = ${l}.` : `Not equally long: ‖*Tv*‖² = ${l}, and ‖*T*\u2217*v*‖² = ${k}.`)}</p>
              <p>
                {say(
                  even
                    ? `So it is for every *v*. This operator is normal. ${same ? "Its matrix is symmetric, and *T*\u2217 = *T*." : "It is a turn, or a turn and a stretch: it commutes with its adjoint, and has no real eigenvector."}`
                    : `This operator is not normal. ${row !== column ? `One sees it with (1, 0) too: the squares of the first row add up to ${row}, and those of the first column to ${column}.` : "Row and column with the same number are equally long, and still the lengths differ for other vectors."}${l === k ? (v[0] || v[1] ? " For this *v* the lengths agree by accident." : " *v* = 0 says nothing.") : ""}`,
                )}
              </p>
            </>
          ) : (
            <>
              <p>
                <i>Tv</i> = <Triple v={x} />, and <i>T</i>*<i>w</i> = <Triple v={y} />.
              </p>
              <p className="big">
                ⟨<i>Tv</i>, <i>w</i>⟩ = {signed(dot(x, w))} = ⟨<i>v</i>, <i>T</i>*<i>w</i>⟩
              </p>
              <p>
                {say(
                  dot(x, w) === 0
                    ? "Here both products are 0. If *Tv* is perpendicular to *w*, then *v* is perpendicular to *T*\u2217*w*."
                    : same
                      ? "*T* and *T*\u2217 are the same: this operator is self-adjoint."
                      : "The two arrows *Tv* and *T*\u2217*w* may point anywhere. The two numbers always agree.",
                )}
              </p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
