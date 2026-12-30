"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { PAPERS, comb, edges, end, generator, home, sums, type Edge } from "./paper.ts";
import { reduce } from "./words";
import { Word } from "./word";
import "./free.css";

/** Squared paper as the plan of a subgroup, with a comb as the tree. Each arrow outside the comb gives a generator. */
export default function Paper() {
  const [n, go] = useState(1);
  const p = PAPERS[n];
  const all = edges(p);
  const outside = all.filter((e) => !comb(p, e));
  const [at, press] = useState(5);
  const e = outside[at % outside.length];
  const s = 300 / (Math.max(p.m, p.n) + 0.9);
  const [dx, dy] = [(300 - s * (p.m - 0.4)) / 2, (300 - s * (p.n - 0.4)) / 2];
  const spot = (i: number, j: number) => [dx + i * s, 300 - dy - j * s];
  const line = ({ x, i, j }: Edge) => {
    const last = x === "a" ? i === p.m - 1 : j === p.n - 1;
    const d = last ? 0.62 : 1;
    return [spot(i, j), x === "a" ? spot(i + d, j) : spot(i, j + d)];
  };
  const walk = (i: number, j: number) => {
    const h = home(p);
    return `M${[[h, h], [i, h], [i, j]].map(([u, v]) => spot(u, v).map((c) => c.toFixed(1)).join(" ")).join("L")}`;
  };
  const word = generator(p, e);
  const inside = ([u, v]: number[]) => u < p.m && v < p.n;
  const name = (r: string[]) => reduce(r.join(""));
  const [a, b] = sums(word.join(""));
  const near = (x: number, y: number) => {
    const far = (q: Edge) => {
      const [[u, v], [w, z]] = line(q);
      return Math.hypot((u + w) / 2 - x, (v + z) / 2 - y);
    };
    press(outside.reduce((best, q, k) => (far(q) < far(outside[best]) ? k : best), 0));
  };
  const points = p.m * p.n;
  return (
    <>
      <Choose names={PAPERS.map((q) => q.name)} at={n} on={(i) => (go(i), press(0))} label="Which paper" />
      <div className="duo">
        <svg viewBox="0 0 300 300" className="art art--square squared" role="img" aria-label={`Squared paper with ${p.m} columns and ${p.n} rows and a comb in it. One arrow outside the comb is chosen`} onClick={(ev) => {
          const r = ev.currentTarget.getBoundingClientRect();
          near(((ev.clientX - r.left) / r.width) * 300, ((ev.clientY - r.top) / r.height) * 300);
        }}>
          {all.map((q, k) => {
            const [f, t] = line(q);
            return <path key={k} className={`squared__line ${comb(p, q) ? "squared__line--comb" : ""}`} d={`M${f.join(" ")}L${t.join(" ")}`} />;
          })}
          <path className="squared__walk" d={walk(e.i, e.j)} />
          {inside(end(p, e)) && <path className="squared__walk squared__walk--back" d={walk(...end(p, e))} />}
          <path className="squared__now" d={`M${line(e).map((q) => q.join(" ")).join("L")}`} />
          {Array.from({ length: points }, (_, k) => {
            const [x, y] = spot(k % p.m, Math.floor(k / p.m));
            const h = k % p.m === home(p) && Math.floor(k / p.m) === home(p);
            return <circle key={k} className={h ? "squared__home" : "squared__point"} cx={x} cy={y} r={h ? Math.min(8, s / 4) : Math.min(4, s / 8)} />;
          })}
        </svg>
        <div>
          <div className="duo__say" aria-live="polite" style={{ "--say": "16em" } as React.CSSProperties}>
            {p.endless ? (
              <p>A piece of the paper without end, with a comb. In each row except the one through the big point, all arrows <i>a</i> are outside the comb.</p>
            ) : (
              <p>
                {points} points and {2 * points} arrows. The comb has {points - 1} arrows, so <b>{points + 1}</b> are outside. An arrow that leaves the paper comes back in on the other side.
              </p>
            )}
            <p>The chosen arrow gives</p>
            <p className="wordline">
              <Word w={name(word)} powers />
            </p>
            <p>
              The sums of its exponents are {`(${a}, ${b})`.replace(/-/g, "−")}.
            </p>
          </div>
          <div className="choose">
            <button type="button" onClick={() => press((at + 1) % outside.length)}>
              Next arrow
            </button>
          </div>
        </div>
      </div>
    </>
  );
}
