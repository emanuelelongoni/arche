"use client";

import { useRef, useState } from "react";
import { Choose, Grip, Scrub } from "../kit";
import { clamp, dec } from "../numbers";
import { corners, cutsAt, shadow } from "./light";
import "./turn-light.css";

const GIVEN = [
  { name: "from above", deg: 0 },
  { name: "a little slanted", deg: 12 },
  { name: "steeper", deg: 30 },
  { name: "along the diagonal", deg: 45 },
];
const S = 230;
const [OX, OY] = [250, 200]; // the middle of the dust

/** The dust C × C after n steps, and its shadow on a line that the reader turns. */
export default function TurnLight() {
  const [deg, setDeg] = useState(12);
  const [n, setN] = useState(3);
  const svg = useRef<SVGSVGElement>(null);
  const [c, s] = [Math.cos((deg * Math.PI) / 180), Math.sin((deg * Math.PI) / 180)];
  const pieces = shadow(n, deg);
  const length = pieces.reduce((a, [l, r]) => a + r - l, 0);
  // The line of the shadow runs below the dust, in the direction (c, s). Up is up.
  const off = 185;
  const on = (v: number) => {
    const u = (v - (c + s) / 2) * S;
    return [OX + u * c + off * s, OY - u * s + off * c];
  };
  const P = (v: number) => on(v).map((x) => x.toFixed(1)).join(" ");
  const end = on((c + s) / 2 + 0.78);
  const turn = (d: number) => setDeg(clamp(Math.round(d), 0, 90));
  const cuts = cutsAt(deg);
  const whole = pieces.length === 1;
  return (
    <>
      <p>
        Turn the line on which the shadow falls: the angle is <Scrub value={deg} min={0} max={90} px={6} label="The angle in degrees" show={(v) => `${v}°`} on={turn} />. The light comes at a right angle to it. The dust is drawn after <Scrub value={n} min={1} max={5} px={24} label="The number of steps" on={setN} /> {n === 1 ? "step" : "steps"}.
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.deg === deg)} on={(i) => setDeg(GIVEN[i].deg)} label="A direction to begin with" />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 520 440" className="art art--square" role="group" aria-label={`The shadow has ${pieces.length} ${whole ? "piece" : "pieces"}`}>
          {pieces.flat().length <= 128 &&
            pieces.flat().map((v, i) => {
              const [x, y] = on(v);
              return <path key={i} className="beam" d={`M${x.toFixed(1)} ${y.toFixed(1)}L${(x - 2 * off * s).toFixed(1)} ${(y - 2 * off * c).toFixed(1)}`} />;
            })}
          <g className="dust">
            {corners(n).map(([x, y], i) => (
              <rect key={i} x={(OX + (x - 0.5) * S).toFixed(1)} y={(OY - (y + 3 ** -n - 0.5) * S).toFixed(1)} width={(S * 3 ** -n).toFixed(2)} height={(S * 3 ** -n).toFixed(2)} />
            ))}
          </g>
          <path className="axis" d={`M${P((c + s) / 2 - 0.78)}L${P((c + s) / 2 + 0.78)}`} />
          {pieces.map(([l, r], i) => (
            <path key={i} className="shade" d={`M${P(l)}L${P(r)}`} />
          ))}
          <Grip svg={svg} x={Number(end[0].toFixed(1))} y={Number(end[1].toFixed(1))} now={deg} kind="b" label="Turn the line" move={(px, py) => turn((Math.atan2(OY - py, px - OX) * 180) / Math.PI + (Math.atan2(off, 0.78 * S) * 180) / Math.PI)} nudge={(d) => turn(deg + d)} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em", "--say-narrow": "15em" } as React.CSSProperties}>
          <p className="big">{whole ? "The shadow has no gap." : `The shadow has ${pieces.length} pieces.`}</p>
          <p>
            {whole ? `From end to end it is ${dec(length)} long.` : `Together they are ${dec(length)} long. From end to end the shadow measures ${dec(c + s)}.`}
          </p>
          <p>
            {whole
              ? "And no gap will come with more steps: each square is replaced by four smaller ones, and in this direction their shadows cover the shadow of the square."
              : deg % 90 === 0
                ? "Here whole columns of squares stand behind each other. With each step a third of what was left is lost, so the shadow of the dust itself has the length 0."
                : n < cuts
                  ? `More steps will cut it further, but not for ever: the shadow of the dust itself consists of ${2 ** cuts} segments.`
                  : `And no step will cut it further. The shadow of the dust itself consists of ${2 ** cuts} segments. The nearer the light comes to a side of the square, the more there are, and from 19° to 71° there is only one.`}
          </p>
        </div>
      </div>
    </>
  );
}
