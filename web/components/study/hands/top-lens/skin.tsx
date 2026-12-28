"use client";

import { useState } from "react";
import { Scrub, signed } from "../kit";
import { gcd } from "../numbers";
import { inverse, mod, strands } from "./lens";
import "./lens.css";

const [LEFT, TOP, SIDE] = [54, 20, 340];
const MOST = 14;

/** A pair of ends, without the common divisor that would only run through the same line again. */
export default function Skin() {
  const [{ p, q, way }, put] = useState({ p: 5, q: 2, way: [2] });
  const d = gcd(p, q);
  const go = (to: number) => put({ p, q: to, way: [...way, to].slice(-6) });
  const back = d === 1 ? inverse(mod(q, p), p) : 0;
  return (
    <>
      <p className="hands__line">
        The line goes <Scrub value={p} min={2} max={9} label="How often the line goes along the ring" on={(v) => put({ p: v, q, way: [q] })} /> times along the ring and <Scrub value={q} min={-MOST} max={MOST} label="How often the line goes round the tyre" on={(v) => put({ p, q: v, way: [v] })} /> {Math.abs(q) === 1 ? "time" : "times"} round.
      </p>
      <div className="duo">
        <svg viewBox="0 0 420 410" className="art art--square" role="img" aria-label={`The skin of a filled ring, cut open to a square, with a line that goes ${p} times upwards and ${signed(q)} times to the right`}>
          <rect x={LEFT} y={TOP} width={SIDE} height={SIDE} className="skin__field" />
          <line x1={LEFT} y1={TOP + SIDE} x2={LEFT + SIDE} y2={TOP + SIDE} className="skin__rim" />
          {strands(p, q).map(([a, b, c, e], i) => (
            <line key={i} x1={at(LEFT + a * SIDE)} y1={at(TOP + SIDE - b * SIDE)} x2={at(LEFT + c * SIDE)} y2={at(TOP + SIDE - e * SIDE)} className="skin__line" />
          ))}
          <text x={LEFT + SIDE / 2} y={TOP + SIDE + 28} className="skin__name">
            round the tyre
          </text>
          <text transform={`translate(${LEFT - 22} ${TOP + SIDE / 2}) rotate(-90)`} className="skin__name">
            along the ring
          </text>
        </svg>
        <div>
          <div className="duo__say" aria-live="polite" style={{ "--say": "10.5em" } as React.CSSProperties}>
            {d === 1 ? (
              <>
                <p className="lab">glued along this line</p>
                <p className="big">
                  L({p}, {signed(q)})
                </p>
                <p>
                  The line meets the rim of the disc {p} times.
                  {way.length > 1 && <> So far, all the same space: q = {way.map(signed).join(", ")}.</>}
                </p>
              </>
            ) : (
              <>
                <p className="lab">{p} and {signed(q)} have the common divisor {d}</p>
                <p className="big">The line closes too early.</p>
                <p>
                  After {p / d} {p / d === 1 ? "time" : "times"} along it is back at its beginning. No disc has a rim that runs {d} times over the same line.
                </p>
              </>
            )}
          </div>
          <p className="hands__acts">
            <button type="button" className="btn" disabled={d > 1 || q + p > MOST} onClick={() => go(q + p)}>
              Twist the ring
            </button>
            <button type="button" className="btn" disabled={d > 1 || q - p < -MOST} onClick={() => go(q - p)}>
              Twist it back
            </button>
            <button type="button" className="btn" disabled={d > 1} onClick={() => go(-q)}>
              Look in a mirror
            </button>
            <button type="button" className="btn" disabled={d > 1} onClick={() => go(-back)}>
              Exchange the two rings
            </button>
          </p>
        </div>
      </div>
    </>
  );
}
const at = (v: number) => Math.round(v * 10) / 10;
