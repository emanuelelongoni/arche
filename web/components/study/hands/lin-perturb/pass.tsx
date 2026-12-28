"use client";

import { useRef } from "react";
import { Grip, Scrub, kept } from "../kit";
import { clamp, dec } from "../numbers";
import "./sums.css";

/** Both in hundredths. */
const own = kept({ t: -60, c: 15 });
const n1 = (x: number) => +x.toFixed(1);
const X = (t: number) => n1(230 + 200 * t);
const Y = (v: number) => n1(150 - 120 * v);

/** Two eigenvalues that come close, and the eigenvector that turns meanwhile. */
export default function Pass() {
  const { t: t100, c: c100 } = own.use();
  const svg = useRef<SVGSVGElement>(null);
  const [t, c] = [t100 / 100, c100 / 100];
  const r = Math.hypot(t, c);
  const curve = (s: number) => Array.from({ length: 101 }, (_, i) => (i - 50) / 50).map((u, i) => `${i ? "L" : "M"}${X(u)} ${Y(s * Math.hypot(u, c))}`).join("");
  const free = r === 0;
  const f = free ? 0 : Math.atan2(c, t) / 2;
  const deg = Math.round((f * 180) / Math.PI);
  const arrow = (g: number, l: number) => `M150 150L${n1(150 + l * Math.cos(g))} ${n1(150 - l * Math.sin(g))}`;
  return (
    <div className="push">
      <p>
        Lead <i>t</i> from left to right. Here it is {dec(t)}. The entry <i>c</i> beside the diagonal is <Scrub value={c100} min={0} max={50} px={8} label="The entry c, in hundredths" show={(v) => dec(v / 100)} on={(v) => own.set({ c: v })} />.
      </p>
      <div className="duo">
        <svg ref={svg} viewBox="0 0 460 300" className="art" role="group" aria-label={`The two eigenvalues for every t. At ${dec(t)} they are ${dec(r)} and ${dec(-r)}`}>
          <path className="axis" d="M20 150H440" />
          <path className="push__faint" d={`M${X(-1)} ${Y(1)}L${X(1)} ${Y(-1)}M${X(-1)} ${Y(-1)}L${X(1)} ${Y(1)}`} strokeDasharray="3 5" />
          <path className="push__level" d={curve(1)} />
          <path className="push__level" data-low="" d={curve(-1)} />
          <path className="axis" d={`M${X(t)} 20V280`} />
          <circle cx={X(t)} cy={Y(r)} r={7} fill="var(--canopy)" />
          <circle cx={X(t)} cy={Y(-r)} r={7} fill="var(--other)" />
          <Grip svg={svg} x={X(t)} y={150} now={t100} min={-100} max={100} says={`t is ${dec(t)}`} kind="b" label="The parameter t" move={(x) => own.set({ t: clamp(Math.round((x - 230) / 2), -100, 100) })} nudge={(d) => own.set({ t: clamp(t100 + 5 * d, -100, 100) })} />
        </svg>
        <svg viewBox="0 0 300 300" className="art art--square" role="img" aria-label={free ? "Every direction is an eigenvector" : `The eigenvector for the larger eigenvalue, at ${deg} degrees`}>
          <circle className="push__orbit" cx={150} cy={150} r={110} />
          <path className="axis" d="M30 150H270M150 30V270" />
          {!free && <path className="push__level" d={arrow(f, 110) + arrow(f + Math.PI, 110)} />}
          {!free && <path className="push__level" data-low="" d={arrow(f + Math.PI / 2, 110) + arrow(f - Math.PI / 2, 110)} />}
          <text x={284} y={155}>
            e₁
          </text>
          <text x={150} y={22}>
            e₂
          </text>
        </svg>
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "5.5em" } as React.CSSProperties}>
        <p className="big">{free ? "Both eigenvalues are 0." : `${dec(r)} and ${dec(-r)}. The larger one has an eigenvector at ${deg}°.`}</p>
        <p>
          {free
            ? "The matrix is zero, and every direction is an eigenvector. Just before, the larger eigenvalue belonged to e₂. Just after, it belongs to e₁."
            : c === 0
              ? `The larger eigenvalue belongs to ${t < 0 ? "e₂" : "e₁"}. The two lines cross at 0, and there the directions change places.`
              : Math.abs(t) <= c
                ? "Here the eigenvalues are closest, and the directions turn fastest. The smaller c is, the faster."
                : `The larger eigenvalue belongs to a direction that is nearer to ${t < 0 ? "e₂ than to e₁" : "e₁ than to e₂"}.`}
        </p>
      </div>
    </div>
  );
}
