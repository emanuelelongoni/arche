"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { Said, round } from "../ana-shared/plot";
import { gcd } from "../numbers";
import { walk } from "./walk";

const [C, U, R] = [230, 205, 165];
const at = (x: number) => [C + R * Math.cos(2 * Math.PI * x), U - R * Math.sin(2 * Math.PI * x)];

/** The orbit of a fraction under doubling, and the orbit of its shadow. */
export default function Shadow() {
  const [m, setM] = useState(5);
  const [k0, setK] = useState(1);
  const k = Math.min(k0, m - 1);
  const up = walk((r) => (2 * r) % m, k);
  const down = walk((r) => Math.min((2 * r) % m, (m - ((2 * r) % m)) % m), Math.min(k, m - k));
  const all = [...up.tail, ...up.cycle];
  const [p, q] = [up.cycle.length, down.cycle.length];
  const named = (r: number) => (r === 0 ? "0" : `${r / gcd(r, m)}/${m / gcd(r, m)}`);
  return (
    <>
      <p>
        Begin at <Scrub value={k} min={1} max={m - 1} px={16} label="The numerator" on={setK} /> parts of a full turn that is cut into <Scrub value={m} min={3} max={63} px={9} label="The number of parts" on={(v) => setM(v)} />.
      </p>
      <div className="duo">
        <svg viewBox="0 0 460 430" className="art art--square" role="img" aria-label={`The orbit of ${named(k)} under doubling and its shadow on the diameter`}>
          <circle className="rl-thin" cx={C} cy={U} r={R} />
          <path className="axis" d={`M${C - R} ${U}H${C + R}`} />
          {all.map((r) => (
            <path key={`s${r}`} className="rl-dash" d={`M${at(r / m).map(round).join(" ")}V${U}`} />
          ))}
          {all.map((r) => {
            const [x, y] = at(r / m);
            const [u, v] = at(((2 * r) % m) / m);
            const d = Math.hypot(u - x, v - y);
            if (d < 1) return null;
            const [ex, ey] = [(u - x) / d, (v - y) / d];
            const [hx, hy] = [u - 9 * ex, v - 9 * ey];
            return <path key={`a${r}`} className="rl-a" d={`M${round(x)} ${round(y)}L${round(hx)} ${round(hy)}M${round(hx - 12 * ex - 6 * ey)} ${round(hy - 12 * ey + 6 * ex)}L${round(hx)} ${round(hy)}L${round(hx - 12 * ex + 6 * ey)} ${round(hy - 12 * ey - 6 * ex)}`} />;
          })}
          {all.map((r) => (
            <circle key={`p${r}`} className="rl-dot--a" cx={round(at(r / m)[0])} cy={round(at(r / m)[1])} r={5.5} />
          ))}
          {all.map((r) => (
            <circle key={`q${r}`} className="rl-dot--b" cx={round(at(r / m)[0])} cy={U} r={5.5} />
          ))}
          <text x={C - R} y={U + 24} textAnchor="middle">
            −1
          </text>
          <text x={C + R} y={U + 24} textAnchor="middle">
            1
          </text>
        </svg>
        <Said tall="16em">
          <p className="big">{q === p ? `Cycle and shadow are both ${p} long.` : `The cycle is ${p} long, its shadow ${q}.`}</p>
          <p>
            On the circle: {all.slice(0, 10).map(named).join(", ")}
            {all.length > 10 ? ", …" : ""} {up.tail.length > 0 && `(a tail of ${up.tail.length})`}
          </p>
          <p>{q === p ? "No point of the cycle is the mirror image of another one." : `From each point of the cycle ${q} ${q === 1 ? "step leads" : "steps lead"} to its own mirror image, and the shadow is back.`}</p>
          <p>{q === p ? "Find a point whose shadow is back in half the time." : "Can the shadow ever need less than half the time?"}</p>
        </Said>
      </div>
    </>
  );
}
