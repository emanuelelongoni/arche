"use client";

import { useState } from "react";
import { MOTIONS, goes, same, value, type Motion } from "./square";
import { partner, reduce } from "./words";
import { Word } from "./word";
import "./free.css";

const LONG = 8;
const CORNERS = [[22, 98], [98, 98], [98, 22], [22, 22]];

/** A square of cardboard with a flag on it, after a motion. */
function Card({ m, w, name }: { m: Motion; w: string; name: string }) {
  const p = (i: number) => CORNERS[goes(m, i)];
  const mix = (x: number, y: number) => {
    const [o, u, v] = [p(0), p(1), p(3)];
    return [0, 1].map((k) => (o[k] + (x / 76) * (u[k] - o[k]) + (y / 76) * (v[k] - o[k])).toFixed(1)).join(" ");
  };
  return (
    <figure className="sqcard">
      <svg viewBox="0 0 120 120" className="art sqcard__art" role="img" aria-label={`The square after the program. Corner ${[0, 1, 2, 3].map((i) => `${i + 1} is ${["below left", "below right", "above right", "above left"][goes(m, i)]}`).join(", corner ")}`}>
        <path className="sqcard__edge" d={`M${CORNERS.map((c) => c.join(" ")).join("L")}Z`} />
        <path className="sqcard__flag" d={`M${mix(28, 14)}L${mix(28, 64)}L${mix(56, 52)}L${mix(28, 40)}`} />
        {CORNERS.map((_, i) => (
          <text key={i} x={p(i)[0] + (p(i)[0] < 60 ? 12 : -12)} y={p(i)[1] + (p(i)[1] < 60 ? 18 : -6)}>
            {i + 1}
          </text>
        ))}
      </svg>
      <figcaption>
        {name}
        <br />
        <Word w={w} powers />
      </figcaption>
    </figure>
  );
}

/** Two commands of the reader's choice, a program, and what two helpers make of it. */
export default function Commands() {
  const [a, setA] = useState(1);
  const [b, setB] = useState(4);
  const [w, put] = useState("abA");
  const [ga, gb] = [MOTIONS[a].m, MOTIONS[b].m];
  const count = (c: string) => [...w].reduce((n, x) => n + (x === c ? 1 : x === partner(c) ? -1 : 0), 0);
  const times = (c: string, n: number) => (n < 0 ? c.toUpperCase() : c).repeat(Math.abs(n));
  const sorted = times("a", count("a")) + times("b", count("b"));
  const [v, u] = [value(w, ga, gb), value(sorted, ga, gb)];
  const commute = same(value("ab", ga, gb), value("ba", ga, gb));
  const pick = (c: string, at: number, on: (i: number) => void) => (
    <label className="sqpick">
      <i>{c}</i> is{" "}
      <select value={at} onChange={(e) => on(Number(e.target.value))}>
        {MOTIONS.map((m, i) => (
          <option key={i} value={i}>
            {m.name}
          </option>
        ))}
      </select>
    </label>
  );
  return (
    <>
      <p>
        {pick("a", a, setA)} {pick("b", b, setB)}
      </p>
      <div className="choose" role="group" aria-label="Write the program">
        {[..."aAbB"].map((c) => (
          <button key={c} type="button" disabled={w.length >= LONG} onClick={() => put(w + c)}>
            <Word w={c} />
          </button>
        ))}
        <button type="button" onClick={() => put("")}>
          Empty
        </button>
        <button type="button" onClick={() => put("abAB")}>
          <Word w="abAB" />
        </button>
      </div>
      <div className="sqcards">
        <Card m={v} w={w} name="your program" />
        <Card m={value(reduce(w), ga, gb)} w={reduce(w)} name="first helper" />
        <Card m={u} w={sorted} name="second helper" />
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6em" } as React.CSSProperties}>
        <p>
          The first helper strikes out partners, and the square stands as after your program. The second one also exchanges neighbours <i>a</i> and <i>b</i>, each also as its “undo”, until all <i>a</i> stand on the left, {same(u, v) ? "and this time the square stands the same." : "and now the square stands differently!"}
        </p>
        <p>{commute ? "These two commands commute, so the second helper is harmless for every program." : same(u, v) ? "But these two commands do not commute. Find a program with which the second helper does harm." : "These two commands do not commute."}</p>
      </div>
    </>
  );
}
