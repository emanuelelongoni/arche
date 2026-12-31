"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { Said, round } from "../ana-shared/plot";
import { dec } from "../numbers";
import { against } from "./near";

/** Choose weights, and get a good list on which they give a negative number. */
export default function Wall() {
  const [f, setF] = useState([1, 2, 4, 8, 0, 0]);
  const found = against(f);
  const list = f.map((_, i) => (!found ? 0 : i === found.k ? found.entry : i === found.k + 1 ? 1 : 0));
  const show = (v: number) => (Number.isInteger(v) ? dec(v, 0) : dec(v, 3));
  // the exact entry, as a fraction where the decimals do not end after three places
  const whole = (v: number) => Math.abs(1000 * v - Math.round(1000 * v)) < 1e-9;
  const exact = found && (whole(found.entry) ? show(found.entry) : `${found.entry < 0 ? "−" : ""}${Math.abs(1 + found.next)}/${Math.abs(f[found.k])}`);
  const X = (i: number) => 50 + 66 * i;
  return (
    <>
      <p>
        The first six weights are{" "}
        {f.map((v, i) => (
          <span key={i}>
            {i > 0 && ", "}
            <Scrub value={v} min={-9} max={9} px={12} label={`Weight number ${i + 1}`} on={(w) => setF(f.map((u, j) => (j === i ? w : u)))} />
          </span>
        ))}
        , and all later ones are 0.
      </p>
      <div className="duo">
        <svg viewBox="0 0 460 300" className="art art--square" role="img" aria-label={found ? `The list with ${exact} at place ${found.k + 1} and 1 after it gives −1.` : "All weights are 0."}>
          <text className="rl-left" x="14" y="26">weights</text>
          <text className="rl-left" x="14" y="176">list</text>
          <path className="axis" d="M14 84H446M14 234H446" />
          {f.map((v, i) => (
            <g key={i}>
              <rect className={v < 0 ? "rl-wash--b" : "rl-wash"} x={X(i) - 20} y={round(Math.min(84, 84 - 5 * v))} width="40" height={round(Math.abs(5 * v))} />
              <text x={X(i)} y="146">{show(v)}</text>
              <rect className={list[i] < 0 ? "rl-wash--b" : "rl-wash"} x={X(i) - 20} y={round(Math.min(234, 234 - 4 * list[i]))} width="40" height={round(Math.abs(4 * list[i]))} />
              <text x={X(i)} y="292">{show(list[i])}</text>
            </g>
          ))}
          <text x="446" y="292">…</text>
        </svg>
        <Said tall="13em">
          {found ? (
            <>
              <p className="big">This good list gives −1.</p>
              <p>
                It has {found.k === 5 ? "a 1 at the seventh place, the first one outside the picture" : `the last entry 1, at place ${found.k + 2}`}. At place {found.k + 1} stands {exact}{whole(found.entry) ? "" : `, about ${show(found.entry)}`}. This is the place of the first weight that is not 0.
              </p>
              <p>
                {exact} · {f[found.k] < 0 ? `(${show(f[found.k])})` : show(f[found.k])} + 1 · {found.next < 0 ? `(${show(found.next)})` : show(found.next)} = −1. Choose other weights. What do you have to do so that no such list is found?
              </p>
            </>
          ) : (
            <>
              <p className="big">Now all weights are 0.</p>
              <p>No list gives a negative number, because every list gives 0. But this was not allowed.</p>
            </>
          )}
        </Said>
      </div>
    </>
  );
}
