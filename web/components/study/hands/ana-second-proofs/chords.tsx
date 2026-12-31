"use client";

import { useMemo, useRef, useState } from "react";
import { Choose, Grip, Scrub, signed } from "../kit";
import { clamp, gcd } from "../numbers";
import { Said, graph, round } from "../ana-shared/plot";
import { T, digits, slopes } from "./zigzags";

const [L, R, Q] = [30, 430, 3000];
const X = (x: number) => L + x * (R - L);
const Y = (v: number) => 236 - 290 * v;
/** The point p/3000 as a fraction in lowest terms. */
const said = (p: number) => (p ? `${p / gcd(p, Q)}/${Q / gcd(p, Q)}` : "0");
const GIVEN = [
  { name: "one third", p: 1000 },
  { name: "one fifth", p: 600 },
  { name: "one half", p: 1500 },
  { name: "zero", p: 0 },
];

/** A point of the sum of zigzags, the halves that contain it, and the slopes of the chords over them. */
export default function Chords() {
  const [p, setP] = useState(1000);
  const [n, setN] = useState(3);
  const svg = useRef<SVGSVGElement>(null);
  const curve = useMemo(() => graph((x) => T(x), X, Y, 0, 1, 1024), []);
  const d = digits(p, Q, 40);
  const D = slopes(d);
  // One scale for all the slopes that are drawn, so that the largest of them still fits.
  const unit = Math.min(9, 58 / Math.max(...D.slice(0, 31).map(Math.abs)));
  const S = (v: number) => 330 - unit * v;
  const a = d.slice(0, n).reduce((s, b, i) => s + b / 2 ** (i + 1), 0);
  const b = a + 1 / 2 ** n;
  const put = (v: number) => setP(clamp(Math.round(v), 0, Q - 1));
  const tail = d.slice(20).every((b) => b === 0);
  return (
    <>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.p === p)} on={(i) => setP(GIVEN[i].p)} label="A point" />
      <p>
        Pull the point, and halve <Scrub value={n} min={0} max={12} px={18} label="How many halvings" show={(v) => `${v} ${v === 1 ? "time" : "times"}`} on={setN} />.
      </p>
      <div className="duo">
        <svg ref={svg} viewBox="0 0 460 400" className="art art--square" role="group" aria-label={`The sum of the zigzags, the chord over the interval left after ${n} halvings, and below the slopes of all chords so far`}>
          <rect className="rl-wash" x={X(a)} y={30} width={X(b) - X(a)} height={206} />
          {n > 7 && <path className="rl-thin" d={`M${round(X((a + b) / 2))} 30V236`} />}
          <path className="rl-pale" d={curve} />
          <path className="axis" d={`M${L} 236H${R}`} />
          <path className="rl-b" d={`M${round(X(a))} ${round(Y(T(a)))}L${round(X(b))} ${round(Y(T(b)))}`} />
          <Grip svg={svg} x={X(p / Q)} y={236} now={p} min={0} max={Q - 1} says={said(p)} kind="a" label="The point" move={(x) => put(((x - L) / (R - L)) * Q)} nudge={(k) => put(p + k * 10)} />
          <path className="axis" d={`M${L} 330H${R}`} />
          <path className="rl-a" d={"M" + D.slice(0, 31).map((v, i) => `${round(L + i * 13.3)} ${round(S(v))}`).join("L")} opacity={0.35} />
          <path className="rl-a" d={"M" + D.slice(0, n + 1).map((v, i) => `${round(L + i * 13.3)} ${round(S(v))}`).join("L")} />
          <circle className="rl-dot--b" cx={round(L + n * 13.3)} cy={round(S(D[n]))} r={5} />
        </svg>
        <Said tall="13em">
          <p className="big">The chord has the slope {signed(D[n])}.</p>
          <p>
            The point is {said(p)}, in binary digits 0.{d.slice(0, 12).join("")}… The next digit is {d[n]}, so the next slope will be {signed(D[n])} {d[n] ? "− 1" : "+ 1"} = {signed(D[n + 1])}.
          </p>
          <p>{tail ? "From some place on all digits are 0, and the slopes grow without end." : "Each slope differs by 1 from the one before, so they never settle."}</p>
        </Said>
      </div>
      <p className="lab">Below, the slopes after 0, 1, 2, … halvings. Their scale is chosen so that the first thirty fit.{n > 7 && " The interval is now too narrow to be seen well. The thin upright line shows where it is."}</p>
    </>
  );
}
