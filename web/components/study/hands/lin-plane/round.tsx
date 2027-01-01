"use client";

import { useRef, useState } from "react";
import { Grip } from "../kit";
import { round, Said } from "../ana-shared/plot";
import { Arrow } from "../set-complex/arrow";
import "../set-complex/complex.css";
import { shadow, type Point } from "./plane";
import { plain } from "./table";

const P: Point = [4, 3];
const TILT = Math.atan2(3, 4);
const STEP = 5;
const [S, UNIT] = [460, 38];
const at = ([x, y]: Point): [number, number] => [round(S / 2 + x * UNIT), round(S / 2 - y * UNIT)];
const q = (deg: number): Point => [5 * Math.cos(TILT + (deg * Math.PI) / 180), 5 * Math.sin(TILT + (deg * Math.PI) / 180)];
/** Multiples of the step between two angles, the shorter way round. Angles go from −180 to 180, and the two ends are one direction. */
const turn = (d: number) => ((((d + 180) % 360) + 360) % 360) - 180;
const between = (a: number, b: number) => {
  const d = turn(b - a);
  return Array.from({ length: Math.abs(d) / STEP }, (_, i) => turn(a + Math.sign(d) * STEP * (i + 1)));
};
const X = (deg: number) => round(40 + ((deg + 180) / 360) * 540);
const Y = (v: number) => round(150 - v * 4.6);

/** A basket of fixed length goes round. Its price is drawn against the angle, but only where it has been. */
export default function Round() {
  const [deg, turnTo] = useState(65);
  const [seen, see] = useState<number[]>([65]);
  const svg = useRef<SVGSVGElement>(null);
  const now = q(deg);
  const { dot, t } = shadow(P, now);
  const cost = Math.abs(dot) < 1e-9 ? 0 : Math.round(dot * 100) / 100;
  const go = (d: number) => {
    const n = turn(Math.round(d / STEP) * STEP);
    if (n === deg) return;
    see((s) => [...new Set([...s, ...between(deg, n)])]);
    turnTo(n);
  };
  const dots = seen.flatMap((d) => (d === -180 ? [-180, 180] : [d]));
  const u: Point = [-P[1] / 5, P[0] / 5];
  const foot: Point = [t * P[0], t * P[1]];
  return (
    <>
      <p>
        The prices are <i>p</i> = (4, 3), an arrow of the length 5. The basket <i>q</i> has the length 5 too. Lead it once round the circle. Which basket costs the most, and which curve do the prices draw?
      </p>
      <div className="duo duo--even">
        <svg ref={svg} viewBox={`0 0 ${S} ${S}`} className="art art--square ln-clip" role="group" aria-label="The basket q on a circle, the prices p and the shadow of q">
          <circle className="ln-round" cx={S / 2} cy={S / 2} r={5 * UNIT} />
          <path className="ln-fall" d={`M${at([-8, -6]).join(" ")}L${at([8, 6]).join(" ")}`} />
          <path className="ln-level ln-level--now" d={`M${at([foot[0] - 14 * u[0], foot[1] - 14 * u[1]]).join(" ")}L${at([foot[0] + 14 * u[0], foot[1] + 14 * u[1]]).join(" ")}`} />
          {cost !== 0 && <path className="ln-shadow" d={`M${at([0, 0]).join(" ")}L${at(foot).join(" ")}`} />}
          <Arrow from={at([0, 0])} to={at(P)} kind="b" />
          <Arrow from={at([0, 0])} to={at(now)} short={9} />
          <text className="ln-tag" x={at(P)[0] + 24} y={at(P)[1] - 4}>
            <tspan fontStyle="italic">p</tspan>
          </text>
          <Grip svg={svg} x={at(now)[0]} y={at(now)[1]} now={deg} min={-180} max={180} says={`${plain(deg)} degrees from p, price ${plain(cost)}`} kind="a" label="The basket q" move={(x, y) => go(((Math.atan2(S / 2 - y, x - S / 2) - TILT) * 180) / Math.PI)} nudge={(s) => go(deg + s * STEP)} />
        </svg>
        <div>
          <svg viewBox="0 0 620 320" className="art art--square" role="img" aria-label="The price of q against its angle from p, where q has been">
            <path className="ln-grid" d={`M40 ${Y(25)}H580M40 ${Y(-25)}H580M${X(-90)} ${Y(25)}V${Y(-28)}M${X(90)} ${Y(25)}V${Y(-28)}`} />
            <path className="ln-hop" d={`M40 ${Y(0)}H580M${X(0)} ${Y(28)}V${Y(-28)}M${X(-90)} ${Y(1.5)}V${Y(-1.5)}M${X(90)} ${Y(1.5)}V${Y(-1.5)}`} />
            {dots.map((d) => (
              <circle key={d} className="ln-trace" cx={X(d)} cy={Y(25 * Math.cos((d * Math.PI) / 180))} r={4.5} />
            ))}
            <circle className="dot-a" cx={X(deg)} cy={Y(dot)} r={9} />
            <text className="ln-tag" x={X(0) + 22} y={Y(25) - 8}>25</text>
            <text className="ln-tag" x={X(0) + 28} y={Y(-25) - 8}>−25</text>
            {[-180, -90, 0, 90, 180].map((d) => (
              <text key={d} className="ln-tag" x={X(d)} y={Y(-28) + 26}>
                {plain(d)}°
              </text>
            ))}
          </svg>
          <Said tall="7em">
            <p className="big">
              <i>p</i> · <i>q</i> {Math.abs(dot - cost) < 1e-9 ? "=" : "≈"} {plain(cost)}
            </p>
            <p>
              {deg === 0
                ? "The two arrows point in the same direction. No basket of this length costs more."
                : deg === -180
                  ? "The two arrows point in opposite directions. No basket of this length costs less."
                  : cost === 0
                    ? "A right angle. This basket costs nothing."
                    : `The angle between the two arrows is ${plain(Math.abs(deg))}°.`}
            </p>
            {seen.length >= 72 && <p>You have been everywhere. You know this curve.</p>}
          </Said>
        </div>
      </div>
    </>
  );
}
