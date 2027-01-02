"use client";

import { useMemo, useRef, useState } from "react";
import { Choose, Grip, Scrub } from "../kit";
import { clamp, gcd } from "../numbers";
import { Said, round } from "../ana-shared/plot";
import { fractions, over } from "./shares";

const [L, R, BASE] = [30, 930, 120];
const X = (x: number) => L + x * (R - L);
interface Point {
  name: string;
  x: number;
  /** The point as a fraction in lowest terms, or null if it is none. */
  own: [number, number] | null;
}
const point = (name: string, p: number, q: number): Point => ({ name, x: p / q, own: [p, q] });
/** Every place to which one can pull is a whole number of thousandths, so it is a fraction. */
const pulled = (x: number) => {
  const k = clamp(Math.round(x * 1000), 0, 1000);
  const g = gcd(k, 1000);
  return point("", k / g, 1000 / g);
};
const said = ([p, q]: [number, number]) => (q > 1 ? `${p}/${q}` : `${p}`);
/** For the two roots the first 800 umbrellas decide (the footnote "whole-list" of the reading has the proof): a root x of 1/2 or 11/100 has |x - p/q| >= 1/(200q^2), the kth fraction has q <= k, and 2^(k+1) > 200k^2 from k = 15 on. */
const GIVEN: Point[] = [
  point("one third", 1, 3),
  point("two sevenths", 2, 7),
  { name: "the root of one half", x: Math.SQRT1_2, own: null },
  { name: "the root of 0.11", x: Math.sqrt(0.11), own: null },
  point("0.34", 17, 50),
];
const MOST = 20;
const nth = (n: number) => `${n}${n % 100 > 10 && n % 100 < 14 ? "th" : (["th", "st", "nd", "rd"][n % 10] ?? "th")}`;

/** Umbrellas over the fractions, halved again and again, and one point of the metre. */
export default function Umbrellas() {
  const [m, setM] = useState(0);
  const [at, setAt] = useState<Point>(GIVEN[4]);
  const svg = useRef<SVGSVGElement>(null);
  const list = useMemo(() => fractions(800), []);
  const { own } = at;
  const by = over(at.x, m, list);
  const put = (x: number) => setAt(pulled(x));
  const place = by ? list[by - 1] : null;
  const self = own !== null && (place === null || said(place) === said(own));
  const total = m === 0 ? "1" : `one part in ${(2 ** m).toLocaleString("en-US")}`;
  return (
    <>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.name === at.name)} on={(i) => setAt(GIVEN[i])} label="A point of the metre" />
      <p>
        Halve the umbrellas <Scrub value={m} min={0} max={MOST} px={16} label="How often the umbrellas have been halved" show={(v) => `${v} ${v === 1 ? "time" : "times"}`} on={setM} />, and choose a point.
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
        <Grip svg={svg} x={X(at.x)} y={BASE} now={at.x} min={0} max={1} kind={by || own ? "a" : "b"} label="Your point of the metre" move={(x) => put((x - L) / (R - L))} nudge={(d) => put(at.x + d * 0.005)} />
      </svg>
      <Said tall="7.5em">
        <p className="big">{place ? `Your point is dry, under the umbrella of ${said(place)}, the ${nth(by)} on the list.` : own ? `Your point is the fraction ${said(own)}. It is dry, under its own umbrella.` : "Your point is wet."}</p>
        <p>
          {own
            ? self
              ? "It is this fraction itself, so it stays dry for ever, however narrow its umbrella becomes."
              : `It is the fraction ${said(own)}, so it has an umbrella of its own as well, further down the list, and will stand under that one for ever.`
            : by
              ? `It is no fraction, but it is dry so far. ${m < MOST ? "Halve them once more." : `Even ${MOST} halvings have not made it wet.`}`
              : "It is no fraction, and no umbrella of the whole list covers it. Once wet, always wet: at the later stages the umbrellas are narrower."}{" "}
          Laid side by side, all the umbrellas together cover {total === "1" ? "as much as the whole metre" : `${total} of the metre`}.
        </p>
      </Said>
      <p className="lab">Here the first umbrella begins half a metre wide, so that something can be seen. Every place to which you can pull the point is a fraction with at most three decimals. So only the two roots can get wet.</p>
    </>
  );
}
