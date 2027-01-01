"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { mod } from "../lin-shared/exact";
import { OwnTable, Table, and, whole } from "../lin-shared/parts";
import { nothing, trace, upTo } from "./rules";
import "../lin-invariant/invariant.css";

const TWO = { sizes: [0, 2, 4, 8], names: ["whole numbers", "remainders by 2", "by 4", "by 8"], a: [[0, 1], [2, 0]], most: [2, 2, 4, 6] };
const THREE = { sizes: [0, 2, 3], names: ["whole numbers", "remainders by 2", "by 3"], a: [[1, 1, -2], [1, 1, -2], [1, 1, -2]], most: [3, 3, 3] };
const table = (m: number[][]) => <Table of={m.map((r) => r.map(whole))} />;
const named = (k: number, x: React.ReactNode) => (
  <span className="named" key={k}>
    <span>
      <i>A</i>
      <sup>{k}</sup>
    </span>{" "}
    = {x}
  </span>
);

/** The powers of a matrix of the reader's own: when do the zeros come? With `traces`, three rows and the traces of the powers. */
export default function OwnPowers({ show = "zeros" }: { show?: "zeros" | "traces" }) {
  const g = show === "traces" ? THREE : TWO;
  const [a, set] = useState(show === "traces" ? g.a : [[0, 1], [2, 0]]);
  const [i, over] = useState(show === "traces" ? 0 : 2);
  const p = g.sizes[i];
  const powers = upTo(a, g.most[i], p);
  const at = powers.findIndex(nothing);
  const seen = at < 0 ? powers : powers.slice(0, at + 1);
  const t = powers.map((m) => trace(m, p));
  const zero = t.every((n) => !n);
  const pick = (k: number) => {
    over(k);
    if (g.sizes[k]) set(a.map((r) => r.map((v) => mod(v, g.sizes[k]))));
  };
  return (
    <>
      <Choose names={g.names} at={i} on={pick} label="The numbers" />
      <div className="named__row">
        <span className="named">
          <i>A</i> = <OwnTable of={a} on={set} min={p ? 0 : -5} max={p ? p - 1 : 5} />
        </span>
        {seen.slice(1).map((m, k) => named(k + 2, table(m)))}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": show === "traces" ? "9em" : "7em" } as React.CSSProperties}>
        <p className="big">{at < 0 ? "The zeros never come." : at ? `The zeros come at the power ${at + 1}.` : "It was 0 from the beginning."}</p>
        {show === "traces" ? (
          <>
            <p>
              The traces of <i>A</i>, <i>A</i>
              <sup>2</sup>, <i>A</i>
              <sup>3</sup> are {and(t.map((n) => whole(n)))}.
            </p>
            <p>
              {at >= 0
                ? "They must all be 0."
                : zero
                  ? `All of them are 0, and still no power is 0. Modulo ${p} this can happen, because there ${p} = 0.`
                  : "One trace other than 0 is enough to exclude it."}
            </p>
          </>
        ) : (
          <p>
            {at >= 0
              ? { 0: "With whole numbers it is never later than the second power.", 2: "Modulo 2 it is never later than the second power.", 4: `Modulo 4 it may last until the fourth power.${at < 3 ? " Can you find such a matrix?" : ""}`, 8: `Modulo 8 it may last until the sixth power.${at < 5 ? " Can you find such a matrix?" : ""}` }[p]
              : { 0: "For the second power is not 0.", 2: "For the second power is not 0.", 4: "For the fourth power is not 0.", 8: "For the sixth power is not 0." }[p]}
          </p>
        )}
      </div>
    </>
  );
}
