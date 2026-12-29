"use client";

import { useRef, useState } from "react";
import { Choose, Grip, Scrub } from "../kit";
import { clamp, dec } from "../numbers";
import { ROWS } from "./pace";
import "./exchange.css";

const [L, S, B, H] = [40, 880, 320, 270];
const XS = Array.from({ length: 1761 }, (_, i) => i / 1760);

/** The reader stands at a place and asks from which n on the value is small there. Does one n serve for all places? */
export default function OneForAll() {
  const [i, setI] = useState(0);
  const [x, setX] = useState(0.25);
  const [e, setE] = useState(2);
  const [n, setN] = useState(4);
  const svg = useRef<SVGSVGElement>(null);
  const row = ROWS[i];
  const eps = e / 10;
  const put = (v: number) => setX(clamp(Math.round(v * 100) / 100, 0, i === 2 ? 0.99 : 1));
  const [N, all] = [row.here(x, eps), row.all?.(eps) ?? null];
  const [where, value] = row.run(1000);
  const y = row.f(n, x);
  const ts = row.corners ? row.corners(n) : XS;
  return (
    <>
      <p>
        Pull your place along the axis. The strip is <Scrub value={e} min={1} max={9} px={20} label="The height of the strip, in tenths" show={(v) => dec(v / 10, 1)} on={setE} /> high, and its upper border does not count. You see the function number <Scrub value={n} min={2} max={60} px={8} label="The number of the function" on={setN} />. (The numbers begin with 2 and go on after 60. You can stand only at hundredths, but “every place” means every number from 0 to 1{i === 2 ? ", without 1" : ""}.)
      </p>
      <Choose names={ROWS.map((r) => r.name)} at={i} on={(k) => (setI(k), setX(k === 2 ? 0.75 : 0.25))} label="The functions" />
      <svg ref={svg} viewBox="0 0 960 380" className="art" role="group" aria-label={`The function number ${n}, and the strip`}>
        <rect className="cut-out" x={L} y={B - eps * H} width={S} height={eps * H} />
        <path className="axis" d={`M${L} ${B}H${L + S}`} />
        <path className="hop hop-a" d={`M${ts.map((t) => `${(L + t * S).toFixed(1)} ${(B - row.f(n, t) * H).toFixed(1)}`).join("L")}`} />
        <path className="guide" d={`M${L + x * S} ${B}V${B - y * H}`} />
        {i === 2 && <circle className="left-out" cx={L + S} cy={B - H} r={6} />}
        <circle className={row.low(n, x, eps) ? "found" : "dot-a"} cx={L + x * S} cy={B - y * H} r={7} />
        <text x={L} y={B + 42} textAnchor="middle">0</text>
        <text x={L + S} y={B + 42} textAnchor="middle">1</text>
        <Grip svg={svg} x={L + x * S} y={B} now={x} min={0} max={i === 2 ? 0.99 : 1} kind="b" label="Your place" move={(u) => put((u - L) / S)} nudge={(d) => put(x + d / 100)} />
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9.5em" } as React.CSSProperties}>
        <p className="big">
          {x === 0 ? "At 0 all values are 0." : `At ${dec(x, 2)} you are in the strip for good from number ${N} on.`}
        </p>
        <p>
          {all !== null
            ? `And number ${all} serves for every place: from there on the whole graph lies in the strip.`
            : i === 0
              ? "At places close to 0, but not at 0 itself, one must wait as long as you like. (A small step towards 0 can make it shorter, too.) No number serves for every place."
              : "Nearer to 1 one never waits less, and there is no bound. No number serves for every place."}
        </p>
        <p>
          {all !== null
            ? `Run along with the top: at ${where} the function number 1000 has only the height ${dec(value, 3)}.`
            : `Run along instead of standing still: at ${i === 2 ? "the place whose 1000th power is 0.9, about " : ""}${where}, the function number 1000 still has the height ${dec(value, 1)}.`}
        </p>
      </div>
    </>
  );
}
