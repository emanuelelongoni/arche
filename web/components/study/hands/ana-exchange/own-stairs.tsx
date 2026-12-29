"use client";

import { useRef, useState } from "react";
import { Grip, Scrub } from "../kit";
import { atMost } from "../at-most";
import { about, clamp, dec } from "../numbers";
import { long, off, zigzag, type P } from "./ways";
import "./exchange.css";

const [L, B, S] = [40, 420, 380];

/** The reader pulls one corner. The way is repeated in small copies, and its length does not change. */
export default function OwnStairs() {
  const [p, set] = useState<P>([0.5, 0.9]);
  const [k, setK] = useState(1);
  const svg = useRef<SVGSVGElement>(null);
  const n = 2 ** k;
  const put = (x: number, y: number) => set([x, y].map((v) => clamp(Math.round(v * 20) / 20, 0, 1)) as P);
  const line = (q: P[]) => `M${q.map(([x, y]) => `${(L + x * S).toFixed(1)} ${(B - y * S).toFixed(1)}`).join("L")}`;
  const flat = off(p) < 1e-9;
  return (
    <>
      <p>
        Pull the corner, and make a way of your own. The page repeats it in <Scrub value={k} min={0} max={7} px={26} label="How often the copies were halved" show={(v) => 2 ** v} on={setK} /> small {n === 1 ? "copy" : "copies"}.
      </p>
      <div className="duo">
        <svg ref={svg} viewBox="0 0 460 460" className="art art--square" role="group" aria-label="The square, its diagonal, and your way">
          <rect className="field-edge" x={L} y={B - S} width={S} height={S} />
          <path className="goal" d={line([[0, 0], [1, 1]])} />
          {k > 0 && <path className="hop hop-b" d={line([[0, 0], p, [1, 1]])} />}
          <path className="hop hop-a" d={line(zigzag(p, n))} />
          <Grip svg={svg} x={L + p[0] * S} y={B - p[1] * S} now={p[0]} min={0} max={1} says={`${dec(p[0])} to the right, ${dec(p[1])} upwards`} kind="b" label="The corner of the way" move={(x, y) => put((x - L) / S, (B - y) / S)} nudge={(d, up) => (up ? put(p[0], p[1] + d / 20) : put(p[0] + d / 20, p[1]))} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p>Your way is nowhere farther from the diagonal than {atMost(off(p) / n, 4)}.</p>
          <p className="big">Its length is {about(long(p), 3)}{k ? ", as before" : ""}.</p>
          <p>
            {flat
              ? "You go along the diagonal itself. It has the length √2, about 1.414."
              : "The distance goes to 0 with more and more copies. But with n copies each piece is n times shorter, and there are n times as many. So the length stays what it is, and it is more than that of the diagonal, √2, about 1.414."}
          </p>
          
        </div>
      </div>
    </>
  );
}
