"use client";

import { useRef, useState } from "react";
import { Scrub } from "../kit";
import { dec } from "../numbers";
import { Board, n1 } from "../ana-plane/parts";
import { num } from "../ana-plane/two";
import { pushed } from "./laws";

const LONG = 130;

/** The swing at rest, pushed with cos ωt in a rhythm of the reader's own. */
export default function Rhythm() {
  const [w, set] = useState(0.9);
  const box = useRef<SVGSVGElement>(null);
  const own = Math.abs(w - 1) < 1e-9;
  const all = Array.from({ length: 1301 }, (_, i) => pushed(w, i / 10));
  const bound = own ? Infinity : 2 / Math.abs(1 - w * w);
  const unit = own ? 120 / (LONG / 2) : 120 / bound;
  const [X, Y] = [(t: number) => n1(10 + (t * 680) / LONG), (y: number) => n1(140 - y * unit)];
  const turn = Math.PI / Math.abs(1 - w);
  return (
    <>
      <p>The swing stands still. From now on it gets the push cos ωt. Choose the rhythm ω, and look for 1.</p>
      <Board w={700} h={280} box={box} label={`The swing over the time ${LONG}, pushed in the rhythm ${num(w)}`}>
        <path className="pl-axes" d="M0 140H700" />
        <path className="pl-line pl-line--dash" d={own ? `M10 140L690 ${Y(LONG / 2)}M10 140L690 ${Y(-LONG / 2)}` : `M10 ${Y(bound)}H690M10 ${Y(-bound)}H690`} />
        <path className="pl-line pl-line--a" d={`M${all.map((y, i) => `${X(i / 10)} ${Y(y)}`).join("L")}`} />
      </Board>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9.5em" } as React.CSSProperties}>
        <p>
          <i>ω</i> = <Scrub value={w} min={0.5} max={1.5} step={0.02} px={10} label="The rhythm of the push" show={(v) => dec(v)} on={(v) => set(Math.round(v * 50) / 50)} />
        </p>
        <p className="big">{own ? "The swing goes higher without end." : `The swing never goes beyond ${num(Math.ceil(bound * 10) / 10, 1)}.`}</p>
        <p>
          {own
            ? "The height stays between −t/2 and t/2, on or between the broken lines, and it touches them again and again. They never close. The push and the swing have the same roots, so each of them counts twice."
            : `The broken lines mark 2/|1 − ω²|, and this number is rounded up here. The picture is scaled to it. The push comes more and more out of step. The swings get larger up to about the time ${num(turn, 0)}, and then smaller again. ${Math.abs(w - 1) <= 0.1 ? "The nearer ω is to 1, the longer it goes well and the higher the swing gets. But as long as ω is not 1, there is a bound." : "The four roots are different, so no factor t occurs."}`}
        </p>
      </div>
    </>
  );
}
