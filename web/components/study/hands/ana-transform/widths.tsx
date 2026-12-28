"use client";

import { kept, Scrub } from "../kit";
import { dec } from "../numbers";
import { Say, W } from "../ana-fourier/parts";
import { error, wound } from "./bells";

const own = kept({ w: 6, x: 0 });
const XS = Array.from({ length: 401 }, (_, i) => (i / 400) * 7 - 3.5);
const X = (x: number) => +(230 + x * 61.7).toFixed(1);

/** The values of a bell at shifted whole numbers, their sum, and the area. */
export default function Widths() {
  const { w: tenths, x: hundredths } = own.use();
  const [w, x] = [tenths / 10, hundredths / 100];
  const Y = (v: number) => +(236 - (v * 206) / Math.max(1.1, w * 1.08)).toFixed(1);
  const e = error(w, x);
  const p = Math.floor(Math.log10(Math.abs(e)));
  return (
    <>
      <p>
        A bell with the width <Scrub value={tenths} min={3} max={30} px={12} label="Width of the bell" show={(v) => dec(v / 10, 1)} on={(v) => own.set({ w: v })} />, so its area is {dec(w, 1)}. Its values are taken at the whole numbers, all shifted by <i>x</i> = <Scrub value={hundredths} min={0} max={100} step={5} px={12} label="The shift x" show={(v) => dec(v / 100, 2)} on={(v) => own.set({ x: v })} />.
      </p>
      <div className="duo">
        <svg viewBox={`0 0 ${W} 262`} className="art art--square" role="img" aria-label="The bell, its values at the shifted whole numbers, and the sum for every shift">
          <path className="axis" d={`M14 236H${W - 14}`} />
          <path className="wv-edge" d={`M14 ${Y(w)}H${W - 14}`} />
          <path className="wv-t" d={`M${XS.map((s) => `${X(s)} ${Y(Math.exp(-Math.PI * (s / w) ** 2))}`).join("L")}`} />
          <path className="wv-s" d={`M${XS.map((s) => `${X(s)} ${Y(wound(w, s))}`).join("L")}`} />
          {[-4, -3, -2, -1, 0, 1, 2, 3].map((n) => x + n).filter((s) => Math.abs(s) <= 3.5).map((s) => (
            <g key={s}>
              <path className="goal" d={`M${X(s)} 236V${Y(Math.exp(-Math.PI * (s / w) ** 2))}`} />
              <circle className="wv-green" cx={X(s)} cy={Y(Math.exp(-Math.PI * (s / w) ** 2))} r={4} />
            </g>
          ))}
          <text x={230} y={257}>
            0
          </text>
        </svg>
        <Say tall="12em">
          <p className="big">The sum of the values is {dec(wound(w, x), 6)}.</p>
          <p>
            It differs from the area by {Math.abs(e) >= 0.001 ? dec(Math.abs(e), 4) : Math.abs(e) < 1e-300 ? "less than one can compute here" : <>{dec(Math.abs(e) / 10 ** p, 1)} · 10<sup>−{-p}</sup></>}
            {e < 0 ? ", and is smaller" : ""}.
          </p>
          <p>{w < 0.75 ? "This bell is so narrow that the sum depends on where the places lie. Make it wider." : w < 1.5 ? "The sum still moves up and down a little with the shift." : "In the picture one hardly sees any more that the shift changes the sum, although the values themselves are quite different ones."}</p>
        </Say>
      </div>
      <p className="lab">Green: the bell. Orange: the sum for every shift. Dotted: the area.</p>
    </>
  );
}
