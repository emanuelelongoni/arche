"use client";

import { UNSEEN, across, fit, kinds, type Reading } from "../../lib/lab/book";

const W = 720;
const H = 440;
const LEFT = 40;
const NAMES = ["10", "1", "0.1", "0.01", "0.001", "0.0001", "0.00001"];

/** Semi-logarithmic paper, printed in red: the reader's waits in blue, and, once they have said it, their prediction. */
export function Paper({ readings, said }: { readings: Reading[]; said: number | null }) {
  const far = said !== null;
  const right = far ? 5.3 : 3;
  const top = far ? 11 : 7;
  const X = (v: number) => LEFT + ((v + 1) / (right + 1)) * (W - LEFT - 8);
  const Y = (v: number) => H - 50 - (v / top) * (H - 78);
  const up = (v: number) => `M${X(v).toFixed(1)} ${Y(0)}V${Y(top)}`;
  let [fine, middle, bold] = ["", "", ""];
  for (let e = -1; e < right; e++) {
    bold += up(e);
    for (let m = 2; m < 10; m++) {
      const v = e + 1 - Math.log10(m);
      if (v > right) continue;
      if (m === 5) middle += up(v);
      else fine += up(v);
    }
  }
  const parts = far ? 2 : 5;
  for (let i = 0; i <= top * parts; i++) {
    const d = `M${LEFT} ${Y(i / parts).toFixed(1)}H${W - 8}`;
    if (i % parts) fine += d;
    else bold += d;
  }
  const good = readings.filter((r) => !r.struck);
  const line = kinds(readings) > 2 ? fit(readings) : null;
  const end = across(UNSEEN);
  const high = far && said > top;
  const at = far ? (high ? Y(top) : Y(said)) : 0;
  const above = far && !high && !!line && said > line.at + end * line.per;
  const note = high ? `your prediction, ${said} s, far above` : "your prediction";
  return (
    <svg className="semilog" viewBox={`0 -14 ${W} ${H + 22}`} role="img" aria-label={`Waiting times against the nudge, on semi-logarithmic paper. ${good.length ? `${good.length} measured.` : "Nothing is measured yet."}`}>
      <path className="semilog__fine" d={fine} />
      <path className="semilog__middle" d={middle} />
      <path className="semilog__bold" d={bold} />
      <g className="semilog__numbers">
        {Array.from({ length: Math.floor(top / (far ? 2 : 1)) + 1 }, (_, i) => i * (far ? 2 : 1)).map((y) => (
          <text key={y} x={LEFT - 8} y={Y(y) + 5} textAnchor="end">
            {y}
          </text>
        ))}
        {NAMES.slice(0, Math.floor(right) + 2).map((n, i) => (
          <text key={n} x={X(i - 1)} y={H - 30} textAnchor={i === 0 ? "start" : i - 1 + 0.4 > right ? "end" : "middle"} className={i % 2 ? undefined : "semilog__sparse"}>
            {n}°
          </text>
        ))}
      </g>
      <text x={LEFT} y={16}>
        seconds between two turnovers
      </text>
      <text x={W - 8} y={H + 2} textAnchor="end">
        nudge, getting smaller
      </text>
      {far && line && <path className="semilog__line" d={`M${X(-0.7)} ${Y(line.at - 0.7 * line.per)}L${X(end)} ${Y(line.at + end * line.per)}`} />}
      {good.map((r, i) => (
        <path key={i} className="semilog__point" d={`M${X(across(r.nudge)) - 6} ${Y(r.wait) - 6}l12 12m0 -12l-12 12`} />
      ))}
      {far && (
        <>
          <text className="semilog__said" x={X(end) - 14} y={high ? at + 34 : above ? at - 16 : at + 27} textAnchor="end">
            {note}
          </text>
          <circle className="semilog__guess" cx={X(end)} cy={at} r={7} />
        </>
      )}
      {!readings.length && (
        <text className="semilog__said" x={(W + LEFT) / 2} y={H / 2 - 6} textAnchor="middle">
          your measurements will stand here
        </text>
      )}
    </svg>
  );
}
