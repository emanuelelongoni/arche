"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { dec } from "../numbers";
import { partners, walk } from "./cosines";

const [W, H, R] = [460, 420, 170];
const TIMES = ["", "once", "twice"];
const PART = ["", "", "half", "a third", "a quarter", "a fifth", "a sixth", "a seventh", "an eighth"];

/** The reader cuts the circle into n parts, and follows x ↦ x² − 2 from 2cos(360°/n). */
export default function Doubling() {
  const [n, setN] = useState(9);
  const [steps, setSteps] = useState(1);
  const { seen, back } = walk(n);
  const all = partners(n);
  const home = back === seen[0];
  const at = (k: number, s = 1) => [W / 2 + R * Math.cos((2 * Math.PI * k) / n), H / 2 - s * R * Math.sin((2 * Math.PI * k) / n)].map((v) => +v.toFixed(1));
  const cos = (k: number) => dec(2 * Math.cos((2 * Math.PI * k) / n), 4);
  const path = Array.from({ length: Math.min(steps, seen.length) + 1 }, (_, i) => (i < seen.length ? seen[i] : back));
  const done = steps >= seen.length;
  const choose = (m: number) => (setN(m), setSteps(1));
  return (
    <>
      <p>
        Cut the circle into <Scrub value={n} min={3} max={16} label="Parts of the circle" on={choose} /> equal parts, and begin with <i>a</i> = 2 cos {+(360 / n).toFixed(2)}° = {cos(1)}.
      </p>
      <Choose names={["9 parts", "7 parts", "15 parts", "10 parts"]} at={[9, 7, 15, 10].indexOf(n)} on={(i) => choose([9, 7, 15, 10][i])} label="A number of parts to begin with" />
      <div className="duo">
        <svg viewBox={`0 0 ${W} ${H}`} className="art art--square" role="img" aria-label={`The numbers met so far: ${path.map(cos).join(", ")}`}>
          <circle cx={W / 2} cy={H / 2} r={R} className="axis" />
          <path className="axis" d={`M20 ${H / 2}H${W - 20}`} />
          {Array.from({ length: n }, (_, k) => (
            <circle key={k} cx={at(k)[0]} cy={at(k)[1]} r={3} fill="var(--ink-4)" />
          ))}
          {path.slice(1).map((k, i) => (
            <path key={i} className={`hop hop-${i === path.length - 2 ? "b" : "a"}`} d={`M${at(path[i]).join(" ")}L${at(k).join(" ")}`} />
          ))}
          {[...new Set(path)].map((k) => (
            <g key={k}>
              <path className="guide" d={`M${at(k).join(" ")}V${H / 2}`} />
              <circle cx={at(k)[0]} cy={H / 2} r={6} className="dot-a" />
              <circle cx={at(k)[0]} cy={at(k)[1]} r={9} className={k === path.at(-1) ? "dot-b" : "dot-a"} />
            </g>
          ))}
        </svg>
        <div>
          <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
            <p className="big">{!done ? `${path.map(cos).join(" ↦ ")}` : home ? `Back after ${seen.length} ${seen.length === 1 ? "step" : "steps"}.` : "It never comes back to the beginning."}</p>
            <p>
              {!done
                ? `The angle has been doubled ${TIMES[steps] ?? `${steps} times`}. Below the axis a cosine is the same as above it, so we draw all angles above.`
                : home
                  ? all.length === 1
                    ? `Your number is ${cos(1).replace(/\.0+$/, "")}, which is rational. The step leaves it where it is.`
                    : `${n} is odd, and a ↦ a² − 2 belongs to an automorphism of ℚ(a). It has been to all ${all.length} roots of the minimal polynomial of a, one after the other.`
                  : `${n} is even. The first step leads to ${PART[n / 2]} of the circle, and the number there is no root of the minimal polynomial of a. So a ↦ a² − 2 belongs to no automorphism of ℚ(a).`}
            </p>
          </div>
          <p className="hands__acts">
            <button type="button" className="btn btn--primary" onClick={() => setSteps(done ? 1 : steps + 1)}>
              {done ? "Begin again" : "Square it, and subtract 2"}
            </button>
          </p>
        </div>
      </div>
    </>
  );
}
