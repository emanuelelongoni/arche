"use client";

import { useRef, useState } from "react";
import { Scrub } from "../kit";
import { Board, n1 } from "../ana-plane/parts";
import { num } from "../ana-plane/two";
import { looks } from "./logs";

const R = 150;
/** A point of the wheel; the angle is counted from the top, to the right. */
const on = (deg: number, r = R) => `${n1(230 + r * Math.sin((deg * Math.PI) / 180))} ${n1(200 - r * Math.cos((deg * Math.PI) / 180))}`;
const way = (from: number, to: number, r: number) => `M${Array.from({ length: 31 }, (_, i) => on(from + ((to - from) * i) / 30, r)).join("L")}`;

/** A wheel in two pictures of a film: how far it turned, and how far it seems to. */
export default function Coach() {
  const [{ turn, spokes }, set] = useState({ turn: 40, spokes: 8 });
  const box = useRef<SVGSVGElement>(null);
  const seen = looks(turn, spokes);
  const gap = 360 / spokes;
  const doubt = Math.abs(seen - gap / 2) < 1e-6;
  return (
    <>
      <p>A wheel of your own. The coach drives to the right. The pale spokes are the first picture, the dark ones the second.</p>
      <div className="duo">
        <Board box={box} label={`A wheel with ${spokes} spokes, turned by ${turn} degrees`}>
          <circle cx={230} cy={200} r={R} className="pl-line" />
          {Array.from({ length: spokes }, (_, i) => (
            <path key={i} className="pl-line" opacity={0.4} d={`M230 200L${on(i * gap)}`} />
          ))}
          {Array.from({ length: spokes }, (_, i) => (
            <path key={i} className="pl-line pl-line--a" d={`M230 200L${on(i * gap + turn)}`} />
          ))}
          {turn > 0 && <path className="pl-line pl-line--a" d={way(0, turn, R + 26)} />}
          {Math.abs(seen) > 0.05 && <path className="pl-line pl-line--b" d={way(0, seen, R + 12)} />}
          <path className="pl-line pl-line--a" d={`M${on(turn, R + 19)}L${on(turn, R + 33)}`} />
          <path className="pl-line pl-line--b" d={`M${on(seen, R + 5)}L${on(seen, R + 19)}`} />
          <circle cx={230} cy={200} r={8} className="pl-speck" />
        </Board>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
          <p>
            The wheel has <Scrub value={spokes} min={3} max={16} px={18} label="How many spokes" on={(v) => set((s) => ({ ...s, spokes: v }))} /> spokes, and from one picture to the next it turns by <Scrub value={turn} min={0} max={180} px={5} label="The turn in degrees" show={(v) => `${v}°`} on={(v) => set((s) => ({ ...s, turn: v }))} />.
          </p>
          <p className="big">
            {turn === 0 ? "It stands still." : Math.abs(seen) < 0.05 ? "It seems to stand still." : doubt ? "The eye cannot decide." : `It seems to turn ${seen < 0 ? "back" : "forward"} by ${num(Math.abs(seen), 1)}°.`}
          </p>
          <p>
            {turn === 0
              ? "The coach waits."
              : Math.abs(seen) < 0.05
                ? "Every spoke stands exactly where another one was."
                : doubt
                  ? "Both ways to the next pale spoke are equally short."
                  : Math.abs(seen - turn) < 0.05
                    ? "The shortest way is the true one. Drive faster."
                    : `The two pictures look the same as for a turn ${seen < 0 ? "back" : "forward"} by ${num(Math.abs(seen), 1)}°, and the eye takes the shortest way.`}{" "}
            With 24 pictures in a second the wheel makes {num(turn / 15, 2)} rounds a second.
          </p>
        </div>
      </div>
    </>
  );
}
