"use client";

import { Choose, kept, Scrub } from "../kit";
import { dec } from "../numbers";
import { back, line, LINES, polar, ROUND } from "./loops";
import { Said } from "./plane";

const own = kept({ f: 0, R: 2 });
const NAMES = [
  <span key="a">
    1/(1 + z<sup>4</sup>)
  </span>,
  <span key="b">
    cos z/(1 + z<sup>2</sup>)
  </span>,
  <span key="c">
    e<sup>iz</sup>/(1 + z<sup>2</sup>)
  </span>,
];
const POLES = [[1, 3, 5, 7].map((k) => polar(1, k / 8)), [polar(1, 0.25), polar(1, 0.75)], [polar(1, 0.25), polar(1, 0.75)]];
const number = (v: number) => (Math.abs(v) >= 1000 ? dec(v, 0) : dec(v, 3));

/** Along the line and back on a half circle: the sum is fixed, the two parts are not. */
export default function Back() {
  const { f, R } = own.use();
  const pole = R === 1;
  const [there, home] = pole ? [0, 0] : [line(LINES[f], R), back(LINES[f], R)];
  const one = 34;
  const [X, Y] = [230, 262];
  return (
    <>
      <Choose names={NAMES} at={f} on={(i) => own.set({ f: i })} label="The function" />
      <div className="duo">
        <svg viewBox="0 0 460 310" className="art art--square" role="img" aria-label={`From −${R} to ${R} on the line, and back on a half circle`}>
          <path className="axis" d={`M8 ${Y}H452`} />
          <path className="pl-way" d={`M${X - R * one} ${Y}H${X + R * one}`} />
          <path className="pl-dog" d={`M${X + R * one} ${Y}A${R * one} ${R * one} 0 0 0 ${X - R * one} ${Y}`} />
          {POLES[f].map(([x, y], i) => (
            <circle key={i} className="pl-post" cx={+(X + x * one).toFixed(1)} cy={+(Y - y * one).toFixed(1)} r={5} />
          ))}
          <text x={X - R * one} y={Y + 24}>
            −{dec(R, 2)}
          </text>
          <text x={X + R * one} y={Y + 24}>
            {dec(R, 2)}
          </text>
        </svg>
        <Said tall="14em">
          <p>
            The half circle has the radius <i>R</i> = <Scrub value={R} min={0.5} max={6} step={0.25} px={14} label="R" show={(v) => dec(v, 2)} on={(v) => own.set({ R: v })} />.
          </p>
          {pole ? (
            <p className="big">Now the way runs through a pole. There is no integral.</p>
          ) : (
            <>
              <dl className="pl-list">
                <dt>on the line</dt>
                <dd>{number(there)}</dd>
                <dt>on the way back</dt>
                <dd>{number(home)}</dd>
                <dt>together</dt>
                <dd>{number(R > 1 ? ROUND[f] : 0)}</dd>
              </dl>
              <p className="big">{R < 1 ? "No pole inside yet: line and way back cancel." : f === 1 ? `The way back is not free: it tends to ${dec(Math.PI * Math.sinh(1), 3)}, not to 0.` : "The sum stays, and the way back becomes free."}</p>
              <p>{R < 1 ? "Let the half circle pass over the poles." : f === 1 ? "The sum is fixed here, too. But it says nothing about the line alone." : `So the line alone gives ${dec(ROUND[f], 3)} in the end.`}</p>
            </>
          )}
        </Said>
      </div>
      <p className="lab">Dark: the poles. Green: the line. Orange: the way back.</p>
    </>
  );
}
