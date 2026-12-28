"use client";

import { useMemo, useRef, useState } from "react";
import { Choose, Grip, Scrub } from "../kit";
import { atMost } from "../at-most";
import { clamp, dec } from "../numbers";
import { corners, lies, still, type Frames, type Vec } from "./copier";
import "./contract.css";

const STARTS: { name: string; shape: Vec[][] }[] = [
  { name: "a cat", shape: [[[0.15, 0.05], [0.7, 0.05], [0.72, 0.3], [0.9, 0.55], [0.95, 0.8], [0.88, 0.82], [0.8, 0.6], [0.62, 0.42], [0.42, 0.5], [0.46, 0.72], [0.45, 0.95], [0.34, 0.82], [0.22, 0.82], [0.12, 0.95], [0.1, 0.7], [0.18, 0.48]]] },
  { name: "a letter", shape: [[[0.3, 0.1], [0.45, 0.1], [0.45, 0.42], [0.72, 0.42], [0.72, 0.55], [0.45, 0.55], [0.45, 0.77], [0.8, 0.77], [0.8, 0.9], [0.3, 0.9]]] },
  { name: "a dot", shape: [[[0.77, 0.77], [0.83, 0.77], [0.83, 0.83], [0.77, 0.83]]] },
  { name: "a black sheet", shape: [[[0, 0], [1, 0], [1, 1], [0, 1]]] },
  { name: "nothing", shape: [] },
];
const TEXT: Frames = [[0, 0], [8, 0], [4, 8]];
const [L, S] = [20, 420];
const X = (x: number) => L + x * S;
const Y = (y: number) => L + (1 - y) * S;

/** The reader's own machine: three frames for the copies. What the sheet looks like after some rounds, whatever was on it. */
export default function Machine() {
  const [frames, setFrames] = useState(TEXT);
  const [start, setStart] = useState(0);
  const [n, setN] = useState(2);
  const svg = useRef<SVGSVGElement>(null);
  const ink = useMemo(() => {
    const u = 2 ** -n;
    return corners(frames, n)
      .flatMap(([x, y]) => STARTS[start].shape.map((s) => `M${s.map(([a, b]) => `${X(x + a * u).toFixed(1)} ${Y(y + b * u).toFixed(1)}`).join("L")}Z`))
      .join("");
  }, [frames, start, n]);
  const put = (i: number, x: number, y: number) => setFrames(frames.map((f, j) => (j === i ? [clamp(Math.round(x), 0, 8), clamp(Math.round(y), 0, 8)] : f)));
  const kind = lies(frames);
  const [px, py] = still(frames[0]);
  const blank = STARTS[start].shape.length === 0;
  return (
    <>
      <p>Pull the three frames into which the machine puts its copies. Then choose what lies on it at the beginning.</p>
      <Choose names={STARTS.map((s) => s.name)} at={start} on={setStart} label="The first sheet" />
      <p>
        The sheet after <Scrub value={n} min={0} max={7} px={26} label="Number of rounds" on={setN} /> {n === 1 ? "round" : "rounds"}:
      </p>
      <div className="duo duo--even">
        <svg ref={svg} viewBox="0 0 460 460" className="art art--square" role="group" aria-label="The machine with its three frames">
          <rect className="sheet-edge" x={X(0)} y={Y(1)} width={S} height={S} />
          {frames.map(([a, b], i) => (
            <rect key={i} className="frame-for" x={X(a / 16)} y={Y(b / 16 + 0.5)} width={S / 2} height={S / 2} />
          ))}
          {frames.map(([a, b], i) => (
            <Grip key={i} svg={svg} x={X(a / 16 + 0.25)} y={Y(b / 16 + 0.25)} now={a} min={0} max={8} says={`${a} sixteenths to the right, ${b} up`} kind="a" label={`Frame ${i + 1}`} move={(mx, my) => put(i, ((mx - L) / S - 0.25) * 16, (1 - (my - L) / S - 0.25) * 16)} nudge={(d, upright) => (upright ? put(i, a, b + d) : put(i, a + d, b))} />
          ))}
        </svg>
        <svg viewBox="0 0 460 460" className="art art--square" role="img" aria-label={`The sheet after ${n} rounds`}>
          <rect className="sheet-edge" x={X(0)} y={Y(1)} width={S} height={S} />
          <path className="copied" d={ink} />
        </svg>
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "8em" } as React.CSSProperties}>
        {blank ? (
          <>
            <p className="big">A blank sheet stays blank.</p>
            <p>It is the one start that the machine does not forget. This is why a picture must not be empty.</p>
          </>
        ) : (
          <>
            <p className="big">{n === 0 ? "Nothing has been copied yet." : n > 4 ? "Now choose another start. Can you see a difference?" : `${3 ** n} copies, and ${2 ** n} of them would fit side by side.`}</p>
            <p>
              The distance of this sheet from the last picture is at most <span className="fr"><sup>1</sup>⁄<sub>{2 ** n}</sub></span> of what it was at the beginning, so at most {atMost(Math.SQRT2 * 2 ** -n, n > 3 ? 3 : 2)} of the width of the sheet.
            </p>
            {kind !== "plane" && <p>{kind === "point" ? `Your three frames are one. So the last picture is a single point, at ${dec(px, 2)} to the right and ${dec(py, 2)} up.` : "Your three frames stand in a row. So the last picture lies on one straight line."}</p>}
          </>
        )}
      </div>
    </>
  );
}
