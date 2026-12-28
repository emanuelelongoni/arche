"use client";

import { useRef, useState } from "react";
import { Choose, Grip, signed } from "../kit";
import { clamp, dec } from "../numbers";
import { upTo } from "../grp-permutations/perm";
import { PHI, PSI, fibonacci, parts } from "./series";
import "./series.css";

const U = 34;
const [CX, CY] = [200, 170];
const at = (a: number, b: number) => [Math.round((CX + U * a) * 10) / 10, Math.round((CY - U * b) * 10) / 10];
const GIVEN = [{ name: "3, −1", p: [3, -1] }, { name: "Fibonacci", p: [0, 1] }, { name: "2, 1", p: [2, 1] }];

/** A solution is a point: its first two terms. The two lines cut it into its parts. */
export default function Plane() {
  const [[a, b], set] = useState<number[]>([3, -1]);
  const svg = useRef<SVGSVGElement>(null);
  const [u, v] = parts(a, b);
  const s = fibonacci(a, b, 10);
  const [x, y] = at(a, b);
  const move = (p: number, q: number) => set([clamp(Math.round(p), -5, 5), clamp(Math.round(q), -4, 4)]);
  const [gu, gv] = [at(u, u * PHI), at(v, v * PSI)];
  const seen = u * PHI ** 10;
  return (
    <>
      <p>Drag the point. Its place says how your sequence begins, and from there on each term is the sum of the two before it.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.p[0] === a && g.p[1] === b)} on={(i) => set([...GIVEN[i].p])} label="How the sequence begins" />
      <div className="terms" role="img" aria-label={`The sequence: ${s.map(signed).join(", ")}`}>
        {s.map((t, i) => (
          <span key={i} className={i < 2 ? "terms__from" : ""}>
            {signed(t)}
            <small>{i}</small>
          </span>
        ))}
      </div>
      <div className="duo">
        <svg ref={svg} viewBox="0 0 400 340" className="art art--square plane" role="group" aria-label="The plane of the first two terms">
          {upTo(11).flatMap((i) => upTo(9).map((j) => <circle key={`${i} ${j}`} cx={at(i - 5, 0)[0]} cy={at(0, j - 4)[1]} r={1.8} className="plane__grid" />))}
          <path className="axis" d={`M14 ${CY}H386M${CX} 14V326`} />
          <path className="plane__phi" d={`M${at(-2.8, -2.8 * PHI).join(" ")}L${at(2.8, 2.8 * PHI).join(" ")}`} />
          <path className="plane__psi" d={`M${at(-5.3, -5.3 * PSI).join(" ")}L${at(5.3, 5.3 * PSI).join(" ")}`} />
          <path className="plane__side" d={`M${gu.join(" ")}L${x} ${y}L${gv.join(" ")}`} />
          <circle cx={gu[0]} cy={gu[1]} r={6} className="plane__part" />
          <circle cx={gv[0]} cy={gv[1]} r={6} className="plane__part" />
          <text x={318} y={32}>φ</text>
          <text x={32} y={56}>ψ</text>
          <Grip svg={svg} x={x} y={y} now={a} says={`begins with ${a} and ${b}`} kind="a" label="The first two terms" move={(px, py) => move((px - CX) / U, (CY - py) / U)} nudge={(d, up) => move(a + (up ? 0 : d), b + (up ? d : 0))} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "12em" } as React.CSSProperties}>
          <p className="big">{a || b ? <>{dec(u, 3)} · φⁿ {v < 0 ? "−" : "+"} {dec(Math.abs(v), 3)} · ψⁿ</> : "Nothing but zeros."}</p>
          <p>
            {a || b
              ? `At the place 10 the part with φ is ${dec(seen, 3)}, and your term is ${signed(s[10])}. The part with ψ has shrunk to ${dec(v * PSI ** 10, 3)}.`
              : "Both parts are 0."}
          </p>
          <p>{a || b ? "The light points are the two parts of your sequence. They lie on the lines of the geometric solutions." : ""}</p>
        </div>
      </div>
    </>
  );
}
