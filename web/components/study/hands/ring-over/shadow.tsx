"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { dec } from "../numbers";
import { RAYS, roots, type Root } from "./over";
import "./over.css";

const S = 26;
const say = (r: Root, u: number, c: number) => {
  const whole = (v: number) => Math.abs(Number(v.toFixed(2)) - v) < 1e-9;
  const rounded = ![u + c * r.re, c * r.im, r.re, r.im].every(whole);
  const z = (re: number, im: number) => (Math.abs(im) < 1e-9 ? dec(re) : `${dec(re)} ${im < 0 ? "−" : "+"} ${dec(Math.abs(im))}i`);
  return `${rounded ? "≈ " : ""}(${z(u + c * r.re, c * r.im)}, ${z(r.re, r.im)})`;
};

/** A lamp that can be turned, a curve, and the points whose shadow is u. */
export default function Shadow() {
  const [i, choose] = useState(0);
  const [c4, turn] = useState(0);
  const [u2, move] = useState(3);
  const c = c4 / 4, u = u2 / 2, curve = RAYS[i];
  const ys = roots(curve.eq(u, c)) ?? [];
  const real = ys.filter((r) => r.im === 0);
  const outside = real.filter((r) => Math.max(Math.abs(u + c * r.re), Math.abs(r.re)) * S > 110).length;
  const dots: string[] = [];
  for (let n = -200; n <= 200; n++) {
    const v = n / 40;
    const put = (x: number, y: number) => Math.abs(x) <= 4.2 && Math.abs(y) <= 4.2 && dots.push(`M${(x * S).toFixed(1)} ${(-y * S).toFixed(1)}h.01`);
    for (const r of roots(curve.eq(v, 0)) ?? []) if (r.im === 0) put(v, r.re);
    // The same curve from the other side, where it is steep.
    if (i === 0 && v) put(1 / v, v);
    if (i === 2 && Math.abs(v) <= 1) (put(Math.sqrt(1 - v * v), v), put(-Math.sqrt(1 - v * v), v));
    if (i === 1 && v >= 0) (put(Math.sqrt(v), v), put(-Math.sqrt(v), v));
  }
  const end = (t: number) => `${(u + c * t) * S} ${-t * S}`;
  return (
    <>
      <Choose names={RAYS.map((r) => r.name)} at={i} on={choose} label="The curve" />
      <div className="duo">
        <svg viewBox="-112 -112 224 224" className="ro" role="img" aria-label={`${curve.name} with a ray of light through ${dec(u, 1)} on the axis`}>
          <path className="g" d="M-110 0H110M0 -110V110" />
          <path className="l" style={{ strokeLinecap: "round" }} d={dots.join("")} />
          <path className="o" d={`M${end(4.3)}L${end(-4.3)}`} />
          <circle className="r" cx={u * S} cy={0} r={5} />
          {real.map((r, j) => <circle key={j} className="b" cx={(u + c * r.re) * S} cy={-r.re * S} r={5} />)}
        </svg>
        <div className="duo__say">
          <p>Direction of the light: (<Scrub value={c4} min={-8} max={8} label="First coordinate c of the direction" show={() => dec(c)} on={turn} />, 1)</p>
          <p>Shadow <i>u</i> = <Scrub value={u2} min={-8} max={8} label="Shadow u" show={() => dec(u, 1)} on={move} /></p>
          <div aria-live="polite">
            <p className="big">{ys.length === 0 ? "No point has this shadow." : ys.length === 1 ? "One point has this shadow." : "Two points have this shadow."}</p>
            {ys.map((r, j) => <p key={j}>{say(r, u, c)}</p>)}
            {outside > 0 && <p>{outside === 1 ? "One real point lies" : "Two real points lie"} beyond the ends of the drawn axes.</p>}
            {ys.length > real.length && <p>They are not real, so the picture does not show them.</p>}
          </div>
        </div>
      </div>
    </>
  );
}
