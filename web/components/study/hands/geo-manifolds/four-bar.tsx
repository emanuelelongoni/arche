"use client";

import { useRef, useState } from "react";
import { Choose, Grip, Scrub } from "../kit";
import { apart, curves, ends, flat, reach, slant, type Bars, type Place } from "./linkage";
import "./four-bar.css";

const GIVEN: { name: string; bars: Bars }[] = [
  { name: "a rocker", bars: [3, 3, 4, 5] },
  { name: "a wiper", bars: [2, 5, 4, 5] },
  { name: "a parallelogram", bars: [3, 5, 3, 5] },
];
const [W, H, SIDE] = [470, 400, 220];
const NEAR = 0.13;
const deg = (t: number) => Math.round((Math.atan2(Math.sin(t), Math.cos(t)) * 180) / Math.PI);
const inSquare = ([t, u]: Place) => [t, u].map((v, i) => { const x = (((v / Math.PI + 1) % 2) + 2) % 2; return (i ? 2 - x : x) * (SIDE / 2); });

/** A closed curve on the torus. Where it leaves the square, it goes on a little outside and begins again a little before the other side. */
const drawn = (line: Place[]) => {
  let last = inSquare(line[0]);
  const d = [...line, line[0]].map((p) => {
    const q = inSquare(p);
    const over = q.map((v, i) => SIDE * Math.round((v - last[i]) / SIDE));
    const from = last;
    last = q;
    const at = (v: number[]) => v.map((n) => n.toFixed(1)).join(" ");
    return over.some((v) => v) ? `L${at(q.map((v, i) => v - over[i]))}M${at(from.map((v, i) => v + over[i]))}L${at(q)}` : `L${at(q)}`;
  });
  return `M${d.join("").slice(1)}`;
};

/** Four bars with lengths of the reader's choice. They are moved by hand, and the position is a point on a curve of pairs of angles. */
export default function FourBar() {
  const svg = useRef<SVGSVGElement>(null);
  const [bars, take] = useState(GIVEN[0].bars);
  const [now, go] = useState<Place>(() => curves(GIVEN[0].bars)[0][30]);
  const all = curves(bars);
  // The point of the curves that is nearest to the last position: after a change of the lengths this may be another one.
  const near = all.flatMap((line, i) => line.map((p, k) => ({ i, k, far: apart(p, now) }))).reduce((m, p) => (p.far < m.far ? p : m), { i: -1, k: 0, far: Infinity });
  const line = all[near.i];
  const place = line?.[near.k];
  const [a, b, c, d] = bars;
  // As large as possible, so that no position leaves the picture.
  const reached = [[0, 0], [d, 0], ...all.flatMap((l) => l.flatMap((p) => ends(bars, p)))];
  const [x0, x1, y0, y1] = [0, 1].flatMap((i) => [Math.min, Math.max].map((f) => f(...reached.map((p) => p[i]))));
  const u = Math.min(75, (W - 50) / (x1 - x0), (H - 50) / Math.max(y1 - y0, 1));
  const put = ([x, y]: readonly number[]) => [W / 2 + u * (x - (x0 + x1) / 2), H / 2 - u * (y - (y0 + y1) / 2)].map((v) => Math.round(v * 10) / 10);
  const joint = place && ends(bars, place);
  const [crank, arm] = joint ? [slant(joint, place[0]), slant(joint, place[1])] : [1, 1];
  const { first, second } = reach(bars);
  const round = first[0] >= second[0] && first[1] <= second[1];
  /** Along the curve to the position where the chosen joint is nearest to the pointer, but not by a jump. */
  const pull = (which: 0 | 1) => (x: number, y: number) => {
    const n = line.length;
    let best = { k: near.k, far: Infinity };
    for (let s = -14; s <= 14; s++) {
      const k = (near.k + s + n) % n;
      const [px, py] = put(ends(bars, line[k])[which]);
      const far = Math.hypot(px - x, py - y) + Math.abs(s) * 0.01;
      if (far < best.far) best = { k, far };
    }
    go(line[best.k]);
  };
  const step = (by: number) => go(line[(near.k + 2 * by + line.length) % line.length]);
  const length = (i: number, name: string) => <Scrub value={bars[i]} min={1} max={9} label={`The length of the ${name}`} on={(v) => take(bars.map((l, j) => (j === i ? v : l)) as unknown as Bars)} />;
  const count = all.length;
  return (
    <>
      <p>
        A crank of the length {length(0, "crank")}, a coupler of {length(1, "coupler")}, a second arm of {length(2, "second arm")} and a frame of {length(3, "frame")}. Pull the mechanism by one of its two free joints. Or begin with
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.bars.join() === bars.join())} on={(i) => take(GIVEN[i].bars)} label="Bars to begin with" />
      <div className="duo">
        <svg ref={svg} viewBox={`0 0 ${W} ${H}`} className="art art--square linkage" role="group" aria-label={joint ? `Four bars. The crank has the angle ${deg(place[0])} degrees, the second arm ${deg(place[1])} degrees.` : "Bars that cannot be joined."}>
          <path className="frame" d={`M${put([0, 0]).join(" ")}L${put([d, 0]).join(" ")}`} />
          {joint ? (
            <>
              <path className="rod" data-inline={arm < NEAR || crank < NEAR || undefined} d={`M${[[0, 0], joint[0], joint[1], [d, 0]].map((p) => put(p).join(" ")).join("L")}`} />
              {joint.map((p, i) => {
                const [x, y] = put(p);
                return <Grip key={i} svg={svg} x={x} y={y} now={deg(place[i])} min={-180} max={180} says={`${deg(place[i])} degrees`} kind={i ? "b" : "a"} label={i ? "The end of the second arm" : "The end of the crank"} move={pull(i as 0 | 1)} nudge={step} />;
              })}
            </>
          ) : null}
          {[[0, 0], [d, 0]].map((p, i) => (
            <circle key={i} className="pin" cx={put(p)[0]} cy={put(p)[1]} r={6} />
          ))}
        </svg>
        <div>
          <svg viewBox={`-26 -8 ${SIDE + 34} ${SIDE + 36}`} className="art art--square twoangles" role="img" aria-label={`The square of all pairs of angles, with ${count ? `${count} closed ${count > 1 ? "curves" : "curve"} of positions` : "no position"}.`}>
            <rect width={SIDE} height={SIDE} />
            <svg width={SIDE} height={SIDE}>
              {all.map((l, i) => (
                <path key={i} className="orbit" data-other={i !== near.i || undefined} d={drawn(l)} />
              ))}
            </svg>
            {place && <circle className="here" cx={inSquare(place)[0]} cy={inSquare(place)[1]} r={6} />}
            <text x={SIDE / 2} y={SIDE + 21}>angle of the crank</text>
            <text transform={`translate(-11 ${SIDE / 2}) rotate(-90)`}>angle of the arm</text>
          </svg>
          <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
            {!joint ? (
              <>
                <p className="big">These bars cannot be joined.</p>
                <p>One of them is longer than the three others together.</p>
              </>
            ) : flat(bars) ? (
              <>
                <p className="big">All bars fit on one line.</p>
                <p>{2 * Math.max(...bars) === a + b + c + d ? "The bars can take only this one position." : "In that position the curve crosses itself, and the mechanism can go on in two ways."}</p>
              </>
            ) : (
              <>
                <p className="big">The positions form {count > 1 ? "two circles" : "one circle"}.</p>
                <p>
                  {round ? "The crank can turn all the way round. " : "The crank cannot turn all the way round. "}
                  {arm < NEAR ? "Coupler and second arm are nearly in line. The crank turns back here, and only the angle of the arm is a good coordinate." : crank < NEAR ? "Coupler and crank are nearly in line. The second arm turns back here, and only the angle of the crank is a good coordinate." : "Near this position each of the two angles is a coordinate."}
                </p>
              </>
            )}
          </div>
          {joint && count > 1 && (
            <button type="button" className="drill__link" onClick={() => go(all[(near.i + 1) % count][near.k % all[(near.i + 1) % count].length])}>
              {flat(bars) ? "Go on to the other part of the curve" : "Take it apart and join it on the other circle"}
            </button>
          )}
        </div>
      </div>
    </>
  );
}
