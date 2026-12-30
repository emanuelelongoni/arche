"use client";

import { useState } from "react";
import { Choose, Scrub, signed } from "../kit";
import { CASES, cleared, times, trace, type M2 } from "./glue";
import "./glue.css";

const Matrix = ({ m }: { m: M2 }) => <span className="mg-mat">{m.map((v, i) => <span key={i}>{signed(v)}</span>)}</span>;

/** The corner X of a block matrix after a shear with Y. The reader tries to make it 0. */
export default function Shear() {
  const [i, choose] = useState(0);
  const [Y, put] = useState<M2>([0, 0, 0, 0]);
  const [show, setShow] = useState(false);
  const { A, B, X, stays } = CASES[i];
  const now = cleared(A, B, X, Y);
  const done = now.every((v) => v === 0);
  return (
    <>
      <Choose names={["first", "second", "third"]} at={i} on={(j) => (choose(j), put([0, 0, 0, 0]), setShow(false))} label="Which blocks" />
      <div className="mg-mats">
        <div><i>A</i> = <Matrix m={A} /></div>
        <div><i>B</i> = <Matrix m={B} /></div>
        <div>
          <i>Y</i> =
          <span className="mg-mat">
            {Y.map((v, j) => <Scrub key={j} value={v} min={-9} max={9} label={`Row ${j < 2 ? 1 : 2}, column ${(j % 2) + 1} of Y`} on={(n) => put(Y.map((w, l) => (l === j ? n : w)) as M2)} />)}
          </span>
        </div>
      </div>
      <div className="mg-mats" aria-live="polite">
        <div>the corner <i>X</i> − (<i>AY</i> − <i>YB</i>) = <Matrix m={now} /></div>
      </div>
      <p className="big">{done ? "The corner is empty." : "Change Y until the corner is empty, if you can."}</p>
      <p><button type="button" className="btn" aria-expanded={show} onClick={() => setShow(!show)}>What does no shear change?</button></p>
      {show && (
        <p aria-live="polite">
          {stays.length ? <>With the corner written as <i>a</i>, <i>b</i> above and <i>c</i>, <i>d</i> below: {stays.map((s) => `${s.name} = ${signed(trace(times(s.Z, now)))}`).join(" and ")}. Move <i>Y</i>, and look at them again.</> : <>No sum of its entries with fixed factors, except 0. <i>A</i> and <i>B</i> have no common eigenvalue, and the only <i>Z</i> with <i>ZA</i> = <i>BZ</i> is 0.</>}
        </p>
      )}
    </>
  );
}
