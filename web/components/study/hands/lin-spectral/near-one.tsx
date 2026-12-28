"use client";

import { useRef } from "react";
import { Grip, Scrub, kept } from "../kit";
import { clamp } from "../numbers";
import { say } from "../lin-det/parts";
import { tent } from "./plane2";
import "./near-one.css";

/** The place and half the width of the reader's bump, and their number λ, all in hundredths. */
const own = kept({ m: 60, h: 20, x: 60 });
const [X0, W, BASE, H] = [40, 400, 330, 260];
const three = (n: number) => (Math.round(n * 1000) / 1000).toString();

/** Multiplication by t on a function that lives on a short interval: the value that should become largest (`largest`), or a vector that is almost an eigenvector (`almost`). */
export default function NearOne({ show = "largest" }: { show?: "largest" | "almost" }) {
  const svg = useRef<SVGSVGElement>(null);
  const { m, h, x } = own.use();
  const [p, r] = [m / 100, h / 100];
  const { mean, off } = tent(p, r, x / 100);
  // Of a wide bump the height 1/h is small. It is drawn so that the narrowest one still fits.
  const f = (t: number) => Math.sqrt(Math.max(0, 1 - Math.abs(t - p) / r) / r);
  const ts = Array.from({ length: 81 }, (_, i) => p - r + (i * r) / 40);
  const at = (t: number, y: number) => `${(X0 + t * W).toFixed(1)} ${(BASE - (y / 7.2) * H).toFixed(1)}`;
  const curve = (g: (t: number) => number) => `M${at(0, 0)}L${ts.map((t) => at(t, g(t))).join("L")}L${at(1, 0)}`;
  const set = (a: number, b: number) => {
    const w = clamp(Math.round(b), 2, 50);
    own.set({ h: w, m: clamp(Math.round(a), w, 100 - w) });
  };
  const inside = x >= 0 && x <= 100;
  const far = x < 0 ? -x : x - 100;
  return (
    <>
      <p>
        {say(show === "largest" ? "A unit vector *f*, which is 0 outside a short interval. Pull its peak to another place, and make it" : "Your *f* again. Choose a number *λ*, and look for an *f* that is almost an eigenvector. Its half width is")}{" "}
        <Scrub value={h} min={2} max={50} px={6} label="Half the width of the interval" show={(n) => (show === "largest" ? `${n < 12 ? "narrower" : n > 35 ? "wider" : "narrower or wider"}` : (n / 100).toString())} on={(n) => set(m, n)} />
        {show === "almost" && (
          <>
            , and <i>λ</i> = <Scrub value={x} min={-20} max={120} px={6} label="The number λ" show={(n) => `${n < 0 ? "−" : ""}${Math.abs(n) / 100}`} on={(x) => own.set({ x })} />
          </>
        )}
        .
      </p>
      <div className="duo">
        <svg ref={svg} viewBox="0 0 480 380" className="art art--square" role="group" aria-label={`A function around ${p}, and the same function multiplied by t`}>
          <path className="axis" d={`M10 ${BASE}H470M${X0} 30V${BASE}M${X0 + W} 30V${BASE}`} />
          <path className="bump" d={curve(f)} />
          <path className="bump bump-t" d={curve((t) => t * f(t))} />
          {show === "almost" && <path className="bump-x" d={`M${X0 + (x / 100) * W} 30V${BASE + 8}`} />}
          <text x={X0} y={BASE + 32} className="cap">
            0
          </text>
          <text x={X0 + W} y={BASE + 32} className="cap">
            1
          </text>
          <Grip svg={svg} x={X0 + p * W} y={BASE - (f(p) / 7.2) * H} now={m} min={h} max={100 - h} says={`peak at ${p}`} kind="a" label="The peak of f" move={(px) => set(((px - X0) / W) * 100, h)} nudge={(d) => set(m + d, h)} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          {show === "largest" ? (
            <>
              <p className="big">
                ⟨<i>Tf</i>, <i>f</i>⟩ = {three(mean)}
              </p>
              <p>
                {m + h === 100
                  ? h === 2
                    ? "The tool makes no narrower ones, but you can think of them. Half as wide, and the value is 0.99."
                    : `The interval ends at 1, and still ${three(1 - mean)} is missing. With a narrower one you come nearer.`
                  : "This bump is symmetric, so the value is the place of its peak. Pull the peak to the right as far as it goes."}
              </p>
              <p>{say("Whatever you do, the value stays below 1: *f* has a width, and most of it lies to the left of 1.")}</p>
            </>
          ) : (
            <>
              <p className="big">
                ‖<i>Tf</i> − <i>λf</i>‖ is about {three(off)}.
              </p>
              <p>
                {!inside
                  ? say(`*λ* lies outside the interval from 0 to 1, by ${far / 100}. So for every unit vector *f* the distance is at least ${far / 100}. This *λ* is not in the spectrum.`)
                  : off > 0.12
                    ? say("Bring the peak to *λ*, and make *f* narrow.")
                    : say(`${m === x ? "The peak stands at *λ*. " : ""}Nearly an eigenvector, but it is never 0. A narrower *f* at this place does better, and so *λ* belongs to the spectrum.`)}
              </p>
            </>
          )}
          <p className="lab">
            <span className="key" /> <i>f</i> &ensp; <span className="key key-t" /> <i>Tf</i>
          </p>
        </div>
      </div>
    </>
  );
}
