"use client";

import { useMemo, type CSSProperties } from "react";
import { kept, Scrub } from "../kit";
import { census, curve, draw, howMany, lozenges, type Sides } from "./walkers";
import "./lozenges.css";

const own = kept({ a: 12, b: 12, c: 12, seed: 1 });
const MOST = 14;
const H = Math.sqrt(3) / 2;

/** A tiling of a hexagon with sides of the reader's choice, drawn by lot, and the ellipse that touches the six sides. */
export default function Lot() {
  const { a, b, c, seed } = own.use();
  const { all, line, much, count } = useMemo(() => {
    const s: Sides = [a, b, c];
    const all = lozenges(s, draw(s, seed));
    return { all, line: curve(s), much: howMany(s).toString(), count: census(s, all) };
  }, [a, b, c, seed]);
  // The hexagon in the middle of the picture, as large as it may be.
  const one = Math.min(396 / (H * (a + b)), 396 / (c + (a + b) / 2));
  const X = (t: number) => +(210 + one * H * (t - (a + b) / 2)).toFixed(1);
  const Y = (t: number, x: number) => +(210 - one * (x - t / 2 - (a + c) / 2 + (a + b) / 4)).toFixed(1);
  const path = (points: [number, number][]) => `M${points.map(([t, x]) => `${X(t)} ${Y(t, x)}`).join("L")}Z`;
  const inside = count.inside[0] + count.inside[1] + count.inside[2];
  const how = count.fit === count.outside ? (count.outside === 1 ? "It lies" : "All of them lie") : count.fit === 0 ? (count.outside === 1 ? "It does not lie" : "None of them lies") : `${count.fit} of them ${count.fit === 1 ? "lies" : "lie"}`;
  const fit = `${how} as the corner of the piece asks.`;
  const side = (name: "a" | "b" | "c", v: number) => (
    <>
      <i>{name}</i> = <Scrub value={v} min={1} max={MOST} label={name} on={(n) => own.set({ [name]: n })} />
    </>
  );
  return (
    <>
      <p>
        A hexagon with the sides {side("a", a)}, {side("b", b)} and {side("c", c)}, each of them twice.
      </p>
      <div className="duo duo--even">
        <svg viewBox="0 0 420 420" className="art art--square" role="img" aria-label="A tiling drawn by lot, and the ellipse that touches the six sides">
          {[0, 1, 2].map((k) => (
            <path key={k} className={`loz loz-${k}`} d={all.filter((z) => z.kind === k).map((z) => path(z.corners)).join("")} />
          ))}
          <path className="loz-curve" d={path(line)} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "17em" } as CSSProperties}>
          <p className="big">{much.length < 7 ? `${much} ${much === "1" ? "tiling" : "tilings"}` : `A number of tilings with ${much.length} digits`}</p>
          <p>This one was drawn by lot, and all had the same chance.</p>
          <p>
            {count.outside === 0
              ? "Every lozenge has its middle inside the ellipse. The hexagon is too small to show anything."
              : `${count.outside} ${count.outside === 1 ? "lozenge has its middle" : "lozenges have their middles"} outside of the ellipse or on it. ${fit}`}
            {inside > 0 && ` Inside there are ${count.inside[0]} upright, ${count.inside[1]} falling and ${count.inside[2]} rising ones.`}
          </p>
          <div className="hands__acts">
            <button type="button" className="btn btn--primary" onClick={() => own.set({ seed: seed + 1 })}>
              Draw another one
            </button>
          </div>
        </div>
      </div>
    </>
  );
}
