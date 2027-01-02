"use client";

import { useState } from "react";
import { view } from "../geo-helly/field";
import { Dial, Sheet } from "./parts";
import { at, oval, sixth, type Line, type P } from "./table";

const v = view(40);
/** Half the width and half the height of the picture. */
const [WIDE, HIGH] = [5.5, 5];
const deg = Math.PI / 180;
const FIVE = [20, 195, 70, 300, 120].map((t) => at(t * deg));
const SAY = [
  "Five points of an ellipse, and a line g through the first one. Besides point 1, which point of g belongs to the ellipse?",
  "Draw the lines 12 and 45. They meet in X.",
  "Draw the line 34. It meets g in Z.",
  "Draw the line XZ, and the line 23. They meet in Y.",
  "Draw the line from 5 through Y. It meets g in the sixth point.",
];

/** A sixth point of an ellipse with nothing but straight lines. */
export default function OwnRuler() {
  const [t, turn] = useState(210);
  const [stage, go] = useState(0);
  const [found, keep] = useState<P[]>([]);
  const [ink, see] = useState(false);
  const g: Line = [Math.sin(t * deg), -Math.cos(t * deg), Math.sin(t * deg) * FIVE[0][0] - Math.cos(t * deg) * FIVE[0][1]];
  const s = sixth(FIVE, g);
  const long = (p: P, q: P) => v.line([q[1] - p[1], p[0] - q[0]], (q[1] - p[1]) * p[0] + (p[0] - q[0]) * p[1]);
  const lines: [number, P, P][] = [[1, FIVE[0], FIVE[1]], [1, FIVE[3], FIVE[4]], [2, FIVE[2], FIVE[3]], [3, FIVE[1], FIVE[2]]];
  const names: [number, string, P | undefined][] = [[1, "X", s?.X], [2, "Z", s?.Z], [3, "Y", s?.Y]];
  // The points that the sentence of this stage speaks of, and where they are if one cannot see them well.
  const used = names.filter(([k]) => (stage === 3 ? true : k === Math.min(stage, 3)));
  const places = used.flatMap(([, n, p]) => {
    if (!p) return [];
    const side = (e: number) => [p[1] > HIGH - e ? "upper" : p[1] < e - HIGH ? "lower" : "", p[0] > WIDE - e ? "right" : p[0] < e - WIDE ? "left" : ""].filter(Boolean).join(" and the ");
    return side(0) ? [` The point ${n} lies outside the picture, beyond the ${side(0)} edge.`] : side(0.15) ? [` The point ${n} lies at the ${side(0.15)} edge.`] : [];
  });
  const say = SAY[stage] + places.join("") + (places.some((x) => x.includes("outside")) ? " Turn g towards 210 degrees. There you see all points." : "");
  const kept = !!s && found.some((p) => Math.hypot(p[0] - s.six[0], p[1] - s.six[1]) < 1e-6);
  return (
    <>
      <Dial id="line-g" label="Turn the line g" value={t} min={150} max={330} step={2} on={turn} says={`${t} degrees`} />
      <div className="duo duo--even">
        <Sheet says={say}>
          {ink && <path className="body" d={v.d(oval(4, 3))} />}
          <path className="shy shy--dash" d={v.line([g[0], g[1]], g[2])} />
          {lines.map(([k, p, q], i) => stage >= k && <path key={i} className={`track${stage > k ? " track--soft" : ""}`} d={long(p, q)} />)}
          {s && stage >= 3 && <path className={`track${stage > 3 ? " track--soft" : ""}`} d={long(s.X, s.Z)} />}
          {s && stage >= 4 && <path className="track" d={long(FIVE[4], s.Y)} />}
          {found.map((p, i) => (
            <circle key={i} className="tick" cx={v.x(p)} cy={v.y(p)} r={4} />
          ))}
          {FIVE.map((p, i) => (
            <g key={i}>
              <circle className="crumb" cx={v.x(p)} cy={v.y(p)} r={5.5} />
              <text className="mark" style={{ fontStyle: "normal" }} textAnchor="middle" x={v.x([p[0] * 1.14, 0])} y={v.y([0, p[1] * 1.14]) + 6}>
                {i + 1}
              </text>
            </g>
          ))}
          {names.map(([k, n, p]) => p && stage >= k && (
            <g key={n}>
              <circle className="spot" cx={v.x(p)} cy={v.y(p)} r={5} />
              <text className="mark" x={v.x(p) + 8} y={v.y(p) - 8}>
                {n}
              </text>
            </g>
          ))}
          {s && stage === 4 && <circle className="tick" cx={v.x(s.six)} cy={v.y(s.six)} r={7} />}
        </Sheet>
        <div className="duo__say" aria-live="polite">
          <p>{s || stage < 2 ? say : "Here two of the lines are parallel. Turn g a little."}</p>
          <p className="row">
            {stage < 4 ? (
              <button type="button" className="drill__link" onClick={() => go(stage + 1)}>
                Draw the next line
              </button>
            ) : (
              <button type="button" className="drill__link" disabled={!s || kept} onClick={() => s && !kept && keep([...found, s.six])}>
                Keep this point
              </button>
            )}
          </p>
          {stage === 4 && (
            <>
              <p>{found.length ? `${found.length} ${found.length === 1 ? "point" : "points"} kept.${kept ? " The point on this line is among them. Turn g to find another one." : ""}` : "Keep the point, turn g, and keep the next one."}</p>
              <div className="lamps"><label>
                <input type="checkbox" checked={ink} onChange={(e) => see(e.target.checked)} />{" "}Show the ellipse
              </label></div>
            </>
          )}
        </div>
      </div>
    </>
  );
}
