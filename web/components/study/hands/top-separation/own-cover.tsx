"use client";

import { useRef, useState, type MouseEvent } from "react";
import { Scrub, place } from "../kit";
import { clamp, dec } from "../numbers";
import { END, left, next } from "./cover";
import "./cover.css";

const [W, X0, S] = [640, 60, 260];
const X = (v: number) => X0 + v * S;
const num = (v: number) => dec(v, v < 0.095 ? 3 : 2);

/** The first attempt: the point 0 against a set K, with pairs of open sets that the reader chooses one by one. */
export default function OwnCover() {
  const svg = useRef<SVGSVGElement>(null);
  const [tenths, from] = useState(0);
  const [chosen, choose] = useState<number[]>([1.5]);
  const a = tenths / 10;
  const open = left(a, chosen);
  const least = chosen.length ? Math.min(...chosen) : null;
  const add = (y: number) => choose(chosen.includes(y) ? chosen.filter((z) => z !== y) : [...chosen, y]);
  const press = (e: MouseEvent) => {
    const y = clamp(Math.round(((place(svg.current!, e).x - X0) / S) * 20) / 20, Math.max(a, 0.05), END);
    add(y);
  };
  const further = next(a, chosen);
  return (
    <>
      <p>
        The point is 0, and K goes from{" "}
        <Scrub value={tenths} min={0} max={10} px={16} label="Where K begins, in tenths" show={(v) => (v ? dec(v / 10, 1) : "0 (left out)")} on={(v) => (from(v), choose(chosen.filter((y) => y >= v / 10)))} /> to 2. Press a point y of K to choose its pair: V<sub>y</sub> from y/2 to 3y/2, and U<sub>y</sub> from −y/2 to y/2. Press it again to give the pair back.
      </p>
      <svg ref={svg} viewBox={`0 0 ${W} 190`} className="art art--square cover" role="img" aria-label={`K with ${chosen.length} pairs`}>
        <rect x={X(a)} y={0} width={X(END) - X(a) + 14} height={128} className="cover__area" onClick={press} />
        {chosen.map((y, i) => (
          <path key={y} className="cover__v" d={`M${X(y / 2)} ${22 + (i % 6) * 13}H${Math.min(X(1.5 * y), W)}`} />
        ))}
        <path className="axis" d={`M0 110H${W}`} />
        <path className="cover__k" d={`M${X(a)} 110H${X(END)}`} />
        {open.map(([p, q], i) => (
          <path key={i} className="cover__left" d={`M${X(p)} 110H${X(Math.max(q, p + 0.012))}`} />
        ))}
        {chosen.map((y) => (
          <circle key={y} cx={X(y)} cy={110} r={5} className="cover__y" />
        ))}
        {least !== null && <path className="cover__u" d={`M${X(-Math.min(least / 2, 0.23))} 134H${X(least / 2)}`} />}
        {least !== null && (
          <text x={X(least / 2) + 16} y={141} className="cap">
            U
          </text>
        )}
        <text x={X(END) + 24} y={104} className="cap">
          K
        </text>
        <circle cx={X0} cy={110} r={6} className={a ? "dot-a" : "hole"} />
        <text x={X0} y={176}>
          0
        </text>
        <text x={X(1)} y={176}>
          1
        </text>
        <text x={X(2)} y={176}>
          2
        </text>
      </svg>
      <p className="hands__acts">
        <button type="button" className="btn btn--primary" disabled={further === null || chosen.length >= 12} onClick={() => further !== null && add(further)}>
          Take one more pair
        </button>
        <button type="button" className="drill__link" onClick={() => choose([])}>
          Give all back
        </button>
      </p>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7.5em" } as React.CSSProperties}>
        <p className="big">
          {!chosen.length ? "No pair yet. All of K is uncovered." : open.length ? `${chosen.length} ${chosen.length === 1 ? "pair" : "pairs"}, and a part of K is still uncovered.` : `${chosen.length} ${chosen.length === 1 ? "pair is" : "pairs are"} enough.`}
        </p>
        <p>
          {least === null
            ? "The orange part of the line is what no V contains."
            : !open.length
              ? `The union of the V contains K. The intersection of the U goes from −${num(least / 2)} to ${num(least / 2)}, and it is open, because there are only finitely many. So 0 and K are separated.`
              : a === 0
                ? `Your smallest y is ${num(least)}. No V of yours goes below ${num(least / 2)}, and K does. So it will be after every finite number of pairs.`
                : `The intersection of the U is open, from −${num(least / 2)} to ${num(least / 2)}. But the V do not contain all of K yet.`}
        </p>
      </div>
    </>
  );
}
