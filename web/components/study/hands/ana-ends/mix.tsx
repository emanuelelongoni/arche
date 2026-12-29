"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { Said, graph } from "../ana-shared/plot";
import { SHAPES, left, mixture } from "./ends";

const X = (x: number) => 24 + 422 * x;
const Y = (v: number) => 230 - 165 * v;

/** Add the tones of the even string, one after the other. */
export default function Mix() {
  const [k, setK] = useState(1);
  const [n, setN] = useState(1);
  const { name, at, share } = SHAPES[k];
  const here = share(n);
  return (
    <>
      <Choose names={SHAPES.map((s) => s.name)} at={k} on={setK} label="The shape" />
      <div className="duo">
        <svg viewBox="0 0 470 300" className="art" role="img" aria-label={`${name}, and the sum of its shares in the first ${n} tones`}>
          <path className="axis" d={`M${X(0)} ${Y(0)}H${X(1)}`} />
          <path className="rl-thin" d={graph((x) => here * Math.sin(n * Math.PI * x), X, Y, 0, 1)} />
          <path className="rl-dash" d={graph(at, X, Y, 0, 1)} />
          <path className="rl-a" fill="none" d={graph(mixture(k, n), X, Y, 0, 1, 400)} />
        </svg>
        <Said tall="12em">
          <p>
            The tones up to number <Scrub value={n} min={1} max={25} label="The number of tones" show={String} on={setN} /> are added.
          </p>
          <p>{Math.abs(here) < 1e-9 ? `Tone ${n} has no share in this shape.` : `The last one is ${here.toFixed(4)} · sin ${n === 1 ? "" : n}πx.`}</p>
          <p className="big">The mean square of the error is {left(k, n) < 0.0000005 ? "less than 0.000001" : left(k, n).toFixed(6)}.</p>
          <p>{k === 2 ? "At the two ends the sum is always 0. There it never comes near." : "With more tones the sum comes close at each single place."}</p>
        </Said>
      </div>
      <p className="lab">The dashed line is the shape, the dark one the sum so far, the thin one the last tone.</p>
    </>
  );
}
