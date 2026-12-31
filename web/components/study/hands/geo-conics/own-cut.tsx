"use client";

import { useState } from "react";
import { view } from "../geo-helly/field";
import { dec } from "../numbers";
import { Dial, Sheet } from "./parts";
import { FAR, oval, section, type P } from "./table";

const side = view(14, [0, 8.3]);
const flat = view(30, [2.6, 0]);
const WHAT = { circle: "a circle", ellipse: "an ellipse", parabola: "a parabola", hyperbola: "a hyperbola" };

/** The cone from the side with its balls, and the cut in its own plane. The plane keeps its distance from the tip. */
export default function OwnCut() {
  const [tilt, turn] = useState(28);
  const { kind, balls, a, b, bend } = section(tilt);
  const t = (tilt * Math.PI) / 180;
  const cut: P[][] = [[]];
  for (let i = -180; i <= 180; i++) {
    const s = (i * Math.PI) / 180;
    const r = FAR / (1 + bend * Math.cos(s));
    if (Math.abs(r) < 40) cut[cut.length - 1].push([-r * Math.cos(s), r * Math.sin(s)]);
    else if (cut[cut.length - 1].length) cut.push([]);
  }
  // the pieces of a hyperbola: r > 0 is one branch and r < 0 the other
  const parts = cut.flatMap((p) => p.reduce<P[][]>((out, q, i) => (i && Math.hypot(q[0] - p[i - 1][0], q[1] - p[i - 1][1]) < 14 ? (out[out.length - 1].push(q), out) : [...out, [q]]), []));
  const second = Number.isFinite(a) ? (kind === "hyperbola" ? -1 : 1) * 2 * a * bend : null;
  const [shownFocus, shownBall] = [second === null || Math.abs(second - 2.6) < 7.2, balls.every((s) => { const r = Math.abs(s) * Math.SQRT1_2; return r < 15.6 && s + r < 22.5 && s - r > -5.9; })];
  const hidden = [
    ...(shownBall ? [] : ["a part of one ball or the whole ball"]),
    ...(shownFocus ? [] : [kind === "hyperbola" ? "the other focus and the other branch" : "the other focus"]),
  ];
  return (
    <>
      <Dial id="tilt" label={`The plane is tilted by ${tilt}°`} value={tilt} min={0} max={80} on={turn} says={`${tilt} degrees`} />
      <div className="duo duo--even">
        <Sheet says={`The cone from the side with ${balls.length === 1 ? "one ball" : "two balls"} and the plane`}>
          {balls.map((s) => (
            <path key={s} className="ball" d={side.d(oval(Math.abs(s) * Math.SQRT1_2, Math.abs(s) * Math.SQRT1_2, [0, s]))} />
          ))}
          <path className="track track--soft" d={side.d([[-30, 30], [0, 0], [30, 30]], false) + side.d([[-30, -30], [0, 0], [30, -30]], false)} />
          <path className="shy" d={side.line([Math.sin(t), Math.cos(t)], FAR)} />
        </Sheet>
        <Sheet says={`The cut in its own plane: ${kind === "ellipse" ? "a closed curve" : WHAT[kind]}`}>
          {parts.map((p, i) => (
            <path key={i} className="track" d={flat.d(p, false)} />
          ))}
          <circle className="crumb" cx={flat.x([0, 0])} cy={flat.y([0, 0])} r={5} />
          {second !== null && Math.abs(second) < 40 && <circle className="crumb" cx={flat.x([second, 0])} cy={flat.y([0, 0])} r={5} />}
        </Sheet>
      </div>
      <div className="duo__say" aria-live="polite">
        <p className="big">{kind === "circle" || kind === "ellipse" ? "The cut is a closed curve." : `The cut is ${WHAT[kind]}.`}</p>
        <p>
          {kind === "circle" || kind === "ellipse"
            ? `It is ${dec(2 * a, 1)} long and ${dec(2 * b, 1)} wide. The balls have the radii ${dec(balls[0] * Math.SQRT1_2, 1)} and ${dec(balls[1] * Math.SQRT1_2, 1)}.`
            : kind === "parabola"
              ? "The plane is parallel to exactly one line of the cone. There is only one ball."
              : "The plane cuts both halves of the cone. There is a ball in each of them."}
        </p>
        <p>
          {kind === "circle"
            ? "The dot in the second picture is the point in which both balls touch the plane."
            : kind === "parabola"
              ? "The dot in the second picture is the point in which the ball touches the plane."
              : "The dots in the second picture are the points in which the balls touch the plane."}
          {hidden.length > 0 && ` The pictures show only a part. Outside are ${hidden.join(", and ")}.`}
          {tilt === 28 && " For the cut of the text the plane is tilted by about 27.9°."}
        </p>
      </div>
    </>
  );
}
