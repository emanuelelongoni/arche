"use client";

import { useMemo, useRef, useState } from "react";
import { Choose, Grip, Scrub } from "../kit";
import { clamp } from "../numbers";
import { Said, round } from "../ana-shared/plot";
import { fractions, over } from "./shares";

const [L, R, BASE] = [30, 930, 120];
const X = (x: number) => L + x * (R - L);
const GIVEN = [
  { name: "one third", x: 1 / 3 },
  { name: "two sevenths", x: 2 / 7 },
  { name: "the root of one half", x: Math.SQRT1_2 },
  { name: "0.34", x: 0.34 },
];
const nth = (n: number) => `${n}${n % 100 > 10 && n % 100 < 14 ? "th" : (["th", "st", "nd", "rd"][n % 10] ?? "th")}`;

/** Umbrellas over the fractions, halved again and again, and one point of the metre. */
export default function Umbrellas() {
  const [m, setM] = useState(0);
  const [at, setAt] = useState<{ x: number; name: string }>(GIVEN[3]);
  const svg = useRef<SVGSVGElement>(null);
  const list = useMemo(() => fractions(800), []);
  // The point is one of the list only if it was named as such.
  const own = at.name === "one third" ? 4 : at.name === "two sevenths" ? list.findIndex(([p, q]) => p === 2 && q === 7) + 1 : at.name === "0.34" ? list.findIndex(([p, q]) => p === 17 && q === 50) + 1 : 0;
  const by = over(at.x, m, list) || own;
  const put = (x: number) => setAt({ x: clamp(Math.round(x * 1000) / 1000, 0, 1), name: "" });
  const place = by ? list[by - 1] : null;
  const total = m === 0 ? "1" : `one part in ${(2 ** m).toLocaleString("en-US")}`;
  return (
    <>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.name === at.name)} on={(i) => setAt(GIVEN[i])} label="A point of the metre" />
      <p>
        Halve the umbrellas <Scrub value={m} min={0} max={20} px={16} label="How often the umbrellas have been halved" show={(v) => `${v} ${v === 1 ? "time" : "times"}`} on={setM} />, and choose a point.
      </p>
      <svg ref={svg} viewBox="0 0 960 170" className="art" role="group" aria-label={`The metre with umbrellas over its fractions, halved ${m} times, and your point`}>
        {list.slice(0, 40).map(([p, q], i) => {
          const w = 2 ** -(i + 1 + m);
          const [a, b] = [Math.max(0, p / q - w / 2), Math.min(1, p / q + w / 2)];
          const top = BASE - 78 + Math.min(i, 9) * 6;
          return (
            <g key={i}>
              <path className="rl-thin" d={`M${round(X(p / q))} ${top}V${BASE}`} />
              <path className={i + 1 === by ? "rl-b" : "rl-a"} d={`M${X(a).toFixed(2)} ${top}H${Math.max(X(b), X(a) + 1).toFixed(2)}`} style={{ strokeWidth: 5, strokeLinecap: "butt" }} />
            </g>
          );
        })}
        <path className="axis" d={`M${L} ${BASE}H${R}`} />
        <text x={L} y={BASE + 34}>
          0
        </text>
        <text x={R} y={BASE + 34}>
          1
        </text>
        <Grip svg={svg} x={X(at.x)} y={BASE} now={at.x} min={0} max={1} kind={by ? "a" : "b"} label="Your point of the metre" move={(x) => put((x - L) / (R - L))} nudge={(d) => put(at.x + d * 0.005)} />
      </svg>
      <Said tall="7.5em">
        <p className="big">{by && place ? `Your point is dry, under the umbrella of ${place[0]}${place[1] > 1 ? `/${place[1]}` : ""}, the ${nth(by)} on the list.` : own ? "" : "Your point is wet."}</p>
        <p>
          {own
            ? own === by
              ? "It is this fraction itself, so it stays dry for ever, however narrow its umbrella becomes."
              : "It has an umbrella of its own as well, far down the list, and will stand under that one for ever."
            : by
              ? "It is dry so far. Halve them once more."
              : "None of the first eight hundred umbrellas covers it, and all the others together are too narrow to be seen. Once wet, always wet: the later umbrellas are smaller."}{" "}
          Laid side by side, all the umbrellas together cover {total === "1" ? "as much as the whole metre" : `${total} of the metre`}.
        </p>
      </Said>
      <p className="lab">Here the first umbrella begins half a metre wide, so that something can be seen. A point that you pull stands for any point near the drawn place.</p>
    </>
  );
}
