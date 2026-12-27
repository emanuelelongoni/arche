"use client";

import { Choose, Scrub, kept } from "../kit";
import { clamp, dec } from "../numbers";
import { FACTOR, shown, thermometer } from "./steps";

const COUNTS = [2, 5, 10, 20, 50, 100, 200, 400, 480, 490, 499, 500, 501, 510, 550, 600, 800, 1000, 1500, 2000];
/** How many steps the reader takes, and with which method. */
const own = kept({ i: 12, method: 0 });
const NAMES = ["Euler", "Implicit", "Trapezium"];
const X = (t: number) => 20 + t * 680;
const Y = (v: number) => 210 - clamp(v, -4, 5) * 130;
/** An error in words. */
function Size({ e }: { e: number }) {
  if (e >= 0.001 && e < 1000) return <>{dec(e, e < 0.1 ? 4 : 2)}</>;
  const p = Math.floor(Math.log10(e || 1e-16));
  return (
    <>
      10<sup>{dec(p, 0)}</sup>
    </>
  );
}

/** The hasty thermometer: the number of steps is the reader's, and with `show=three` the method too. */
export default function Thermometer({ show = "one" }: { show?: "one" | "three" }) {
  const { i, ...kind } = own.use();
  const method = show === "one" ? 0 : kind.method;
  const n = COUNTS[i];
  const z = thermometer(method, n);
  const f = FACTOR[method](-1000 / n);
  const g = Math.abs(f);
  const error = Math.abs(z[n] - shown(1));
  const factor = dec(f, g < 1.1 && g > 0.9 ? 3 : g < 10 ? 2 : 0);
  return (
    <>
      {show === "three" && <Choose names={NAMES} at={method} on={(m) => own.set({ method: m })} label="Method" />}
      <p>
        Take <Scrub value={i} min={0} max={COUNTS.length - 1} px={22} show={(v) => COUNTS[v]} label="Number of steps" on={(v) => own.set({ i: v })} /> steps from 0 to 1.
      </p>
      <svg viewBox="0 0 720 340" className="art" role="img" aria-label="The temperature of the air, and the calculated values">
        <defs>
          <clipPath id={`thermometer-${show}`}>
            <rect x={0} y={0} width={720} height={340} />
          </clipPath>
        </defs>
        <g clipPath={`url(#thermometer-${show})`}>
          <path className="axis" d={`M${X(0)} ${Y(0)}H${X(1)}`} />
          <path className="hop hop-b" style={{ strokeWidth: n > 200 ? 1.2 : 1.8 }} d={`M${z.map((v, k) => `${X(k / n).toFixed(1)} ${Y(v).toFixed(1)}`).join("L")}`} />
          <path className="goal" style={{ stroke: "var(--moss)", strokeWidth: 6 }} d={`M${Array.from({ length: 41 }, (_, k) => `${X(k / 40)} ${Y(Math.cos(k / 40)).toFixed(1)}`).join("L")}`} />
          {n <= 50 && z.map((v, k) => <circle key={k} cx={X(k / n)} cy={Y(v)} r={4.5} style={{ fill: "var(--other)" }} />)}
        </g>
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6.5em" } as React.CSSProperties}>
        <p className="big">
          At the time 1 the error is about <Size e={error} />.
        </p>
        <p>
          Each step multiplies a difference by {factor}.{" "}
          {g > 1 + 1e-9
            ? "It comes out on the other side, and farther away. The thermometer in the picture jumps out of it."
            : Math.abs(g - 1) <= 1e-9
              ? "It jumps to the other side, just as far away. So the wrong start is never forgotten."
              : f < 0
                ? g > 0.8
                  ? "It comes out on the other side, a little nearer. So a wrong start is forgotten only slowly."
                  : "It comes out on the other side, but much nearer."
                : f === 0
                  ? "The whole difference is gone after one step."
                  : "It stays on its side and becomes smaller."}
        </p>
      </div>
    </>
  );
}
