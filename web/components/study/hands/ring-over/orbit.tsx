"use client";

import { useState } from "react";
import { Choose, Scrub, signed } from "../kit";
import { distinct, GROUPS } from "./over";
import "./over.css";

const S = 24;
type P = [number, number];
/** Two points and their invariants. Which second points cannot be told from the first one? */
export default function Orbit() {
  const [i, choose] = useState(0);
  const [p, setP] = useState<P>([3, 1]);
  const [q, setQ] = useState<P>([1, 2]);
  const [found, keep] = useState<P[]>([]);
  const G = GROUPS[i], a = G.values(p), b = G.values(q);
  const orbit = distinct(G.orbit(p));
  const put = (r: P) => {
    setQ(r);
    if (G.values(r).join() === a.join() && !found.some((f) => f.join() === r.join())) keep([...found, r]);
  };
  const pair = (u: P, on: (u: P) => void, name: string) => (
    <span>(<Scrub value={u[0]} min={-4} max={4} label={`x of the ${name} point`} on={(n) => on([n, u[1]])} />, <Scrub value={u[1]} min={-4} max={4} label={`y of the ${name} point`} on={(n) => on([u[0], n])} />)</span>
  );
  return (
    <>
      <Choose names={GROUPS.map((g) => g.name)} at={i} on={(j) => (choose(j), keep([]))} label="The group" />
      <div className="duo">
        <svg viewBox="-112 -112 224 224" className="ro" role="img" aria-label={`The points (${p}) and (${q})`}>
          <path className="g" d="M-110 0H110M0 -110V110" />
          {found.map((f) => <circle key={f.join()} className="r" cx={f[0] * S} cy={-f[1] * S} r={8} />)}
          <circle className="a" cx={p[0] * S} cy={-p[1] * S} r={5.5} />
          <circle className="b" cx={q[0] * S} cy={-q[1] * S} r={4} />
        </svg>
        <div className="duo__say">
          <table className="ro-table">
            <tbody>
              <tr><th scope="col">invariant</th><td>first {pair(p, (r) => (setP(r), keep([])), "first")}</td><td>second {pair(q, put, "second")}</td></tr>
              {G.names.map((n, j) => <tr key={n}><th scope="row">{n}</th><td>{signed(a[j])}</td><td>{signed(b[j])}</td></tr>)}
            </tbody>
          </table>
          <p className="big" aria-live="polite">{found.length === orbit.length ? `All ${orbit.length} points are found.` : `Found: ${found.length} points with the invariants of the first one.`}</p>
          <p>Move the second point until all its numbers agree with those of the first one. How many such points are there?</p>
        </div>
      </div>
    </>
  );
}
