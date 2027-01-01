"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { Tap } from "../grp-permutations/draw";
import { round, upTo } from "../grp-permutations/perm";
import { Raised } from "./raised";
import { around, generator, orderOf, powerOf } from "./orders";
import "./classification.css";

const LS = [5, 7, 11, 13, 17, 29];
const SHAPES = ["", "one point", "a line, there and back", "a triangle", "a square"];

/** The residues but 0 in the order of the powers of a generator: to multiply by t is a turn, and the powers of t are the corners of a polygon. */
export default function Square() {
  const [{ l, t }, set] = useState({ l: 13, t: 5 });
  const ring = around(l);
  const place = (x: number, r = 124) => {
    const a = (2 * Math.PI * ring.indexOf(x)) / (l - 1) - Math.PI / 2;
    return [round(160 + r * Math.cos(a)), round(160 + r * Math.sin(a))];
  };
  const d = orderOf(t, l);
  const good = 4 % d === 0;
  const orbit = (x: number) => upTo(d).map((k) => (x * powerOf(t, k, l)) % l);
  const starts = ring.slice(0, (l - 1) / d);
  const four = (l - 1) % 4 === 0;
  const back = powerOf(t, d - 1, l);
  return (
    <>
      <p>The residues other than 0 modulo ℓ. One step on the circle multiplies by {generator(l)}. Try a t: can an element b of order 4 have bab⁻¹ = aᵗ, where a has order ℓ?</p>
      <Choose names={LS.map((x) => `ℓ = ${x}`)} at={LS.indexOf(l)} on={(i) => set({ l: LS[i], t: LS[i] - 1 })} label="The prime ℓ" />
      <div className="duo">
        <svg viewBox="0 0 320 320" className="art art--square rings" role="group" aria-label={`The residues modulo ${l} on a circle`}>
          {[...starts].reverse().map((x) => (
            <path key={x} className={`orbit ${x === 1 ? `orbit--one ${good ? "" : "orbit--no"}` : ""}`} d={`M${orbit(x).map((y) => place(y).join(" ")).join("L")}Z`} />
          ))}
          {ring.map((x) => {
            const [a, b] = place(x);
            return (
              <Tap key={x} x={a} y={b} r={l > 20 ? 14 : 20} label={`t = ${x}`} pressed={x === t} on={() => set({ l, t: x })}>
                <circle r={13} className={`spot ${powerOf(x, 4, l) === 1 ? "is-root" : ""} ${x === t ? "is-now" : ""}`} />
                <text y={5} className="small">
                  {x}
                </text>
              </Tap>
            );
          })}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "16em" } as React.CSSProperties}>
          <p className="big">
            t = {t}: {SHAPES[d] ?? `a way of ${d} steps`}.
          </p>
          <p>
            {d === 1 && "b commutes with a. The group is cyclic."}
            {d === 2 && <>b inverts a, and b² commutes with a. This is Dic<sub>{l}</sub>.</>}
            {d === 4 && (
              <>
                b² inverts a. This is F<sub>{4 * l}</sub>. For t = {back} one runs round the same square the other way, and gets an isomorphic group.
              </>
            )}
            {!good && <Raised>{`b^4 = e must leave a alone. But to multiply four times by t is to multiply by ${powerOf(t, 4, l)}. So no b of order 4 does this.`}</Raised>}
          </p>
          <p>
            {four ? "Two numbers t on the circle give a square" : "No number t on the circle gives a square"}, since 4 {four ? "divides" : "does not divide"} {l - 1}. So for groups with {4 * l} elements and a cyclic subgroup of order 4 there are {four ? "three" : "two"} possibilities up to isomorphism.
          </p>
        </div>
      </div>
    </>
  );
}
