"use client";

import { useRef } from "react";
import { Choose, Grip, kept } from "../kit";
import { clamp, dec } from "../numbers";
import { at, shade, ways } from "./sun";
import "./own-hills.css";

const GIVEN = [
  { name: "three valleys", h: [2, 5, 3, 7, 4, 6, 5, 6, 3] },
  { name: "always up", h: [0, 1, 2, 3, 4, 5, 6, 7, 8] },
  { name: "always down", h: [8, 7, 6, 5, 4, 3, 2, 1, 0] },
  { name: "a plain", h: [4, 4, 4, 4, 4, 4, 4, 4, 4] },
];
/** The reader's own hills: nine heights from 0 to 8. */
const own = kept({ h: GIVEN[0].h });

/** The reader's own hills, once with the sun on the right (`sun`), and once as the way of a hiker (`way`). */
export default function OwnHills({ show = "sun" }: { show?: "sun" | "way" }) {
  const { h } = own.use();
  const svg = useRef<SVGSVGElement>(null);
  const dark = shade(h);
  const { up, down } = ways(h);
  const way = h.map((_, i) => ways(h, i)).map((w) => w.up + w.down);
  const rest = way.map((v, i) => v - (h[i] - h[0]));
  const top = Math.max(8, way[8], ...rest);
  const [U, BASE] = show === "sun" ? [26, 232] : [13, 280]; // the hills keep their scale, only the way above them is fitted
  const X = (x: number) => 30 + x * 80;
  const Y = (y: number) => Number((BASE - y * U).toFixed(1));
  const high = (y: number) => Number((150 - (y / top) * 142).toFixed(1));
  const line = (v: readonly number[], to = Y) => `M${v.map((y, i) => `${X(i)} ${to(y)}`).join("L")}`;
  const put = (i: number, y: number) => own.set({ h: h.map((v, k) => (k === i ? clamp(Math.round(y), 0, 8) : v)) });
  const length = dark.reduce((s, [a, b]) => s + b - a, 0);
  return (
    <>
      <p>{show === "sun" ? "Pull the corners up and down. The sun rises on the right, and the dark parts lie in the shade." : "These are still your hills. Now they are the height of a hiker at the times 0 to 8. Above them, the broken line is the way travelled up and down so far, and the dotted one is this way minus the height gained."}</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.h.join() === h.join())} on={(i) => own.set({ h: GIVEN[i].h })} label="Hills to begin with" />
      <svg ref={svg} viewBox="0 0 720 290" className="art" role="group" aria-label={show === "sun" ? `Hills with ${dark.length} intervals of shade` : `The height, and the way ${way[8]}`}>
        <path className="axis" d={`M30 ${BASE}H670${show === "way" ? "M30 150H670" : ""}`} />
        {show === "sun" && (
          <>
            {[30, 80, 130, 180].map((y) => (
              <path key={y} className="ray" d={`M716 ${y}h-26`} />
            ))}
            {dark.map(([a, b]) => {
              const inner = h.flatMap((y, i) => (i > a && i < b ? [`${X(i)} ${Y(y)}`] : []));
              return (
                <g key={a}>
                  <path className="dark" d={`M${[`${X(a).toFixed(1)} ${Y(at(h, b))}`, `${X(a).toFixed(1)} ${Y(at(h, a))}`, ...inner, `${X(b)} ${Y(at(h, b))}`].join("L")}Z`} />
                  <path className="dark--line" d={`M${X(a).toFixed(1)} ${BASE}H${X(b)}`} />
                </g>
              );
            })}
          </>
        )}
        <path className="hill" d={line(h)} />
        {show === "way" && (
          <>
            <path className="walked" d={line(way, high)} />
            <path className="walked walked--rest" d={line(rest, high)} />
          </>
        )}
        {h.map((y, i) => (
          <Grip key={i} svg={svg} x={X(i)} y={Y(y)} now={y} kind="a" label={`The height at ${i}`} move={(_, py) => put(i, (BASE - py) / U)} nudge={(d) => put(i, y + d)} />
        ))}
      </svg>
      {show === "sun" ? (
        <div className="duo__say" aria-live="polite" style={{ "--say": "9em", "--say-narrow": "15.5em" } as React.CSSProperties}>
          <p className="big">{!dark.length ? "No point lies in the shade." : `${dark.length === 1 ? "One interval" : `${dark.length} intervals`} of shade, together ${dec(length, length % 1 ? 1 : 0)} long.`}</p>
          <p>
            {!dark.length
              ? "Your hills never go up. So no point has something higher to its right."
              : dark.map(([a, b]) => `Between ${dec(a, a % 1 ? 1 : 0)} and ${b} the heights at the ends are ${dec(at(h, a), at(h, a) % 1 ? 1 : 0)} and ${dec(at(h, b), 0)}`).join(". ") + "."}{" "}
            {dark.some(([a, b]) => at(h, a) < at(h, b) - 1e-9) ? "Where the two are different, the shade begins at the very left of the picture. There it is cut off." : dark.length ? "The two ends of each piece are equally high." : ""}
          </p>
        </div>
      ) : (
        <div className="duo__say" aria-live="polite" style={{ "--say": "7em", "--say-narrow": "11em" } as React.CSSProperties}>
          <p className="big">
            Up {up}, down {down}. The way is {up + down}, and the gain is {dec(up - down, 0)}.
          </p>
          <p>
            {!(up + down)
              ? "Your hiker sits still, and all three functions are constant."
              : !down
                ? "Your hiker never goes down, so the way is the gain, and the dotted line stays at 0."
                : !up
                  ? "Your hiker never goes up. The way grows, and the dotted line grows twice as fast."
                  : `The broken line and the dotted line never go down, and the height gained is their difference: ${up + down} − ${2 * down} = ${dec(up - down, 0)} at the end. The dotted line climbs only while the hiker goes down.`}
          </p>
        </div>
      )}
    </>
  );
}
