"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { shadow, sums } from "./groups";
import "./presentations.css";

const STEP = 30;
const [CX, CY] = [320, 195];
const [W, H] = [10, 6];
const P = (x: number, y: number) => `${CX + STEP * x} ${CY - STEP * y}`;
const LETTERS = [
  { c: "a", name: "a", d: [1, 0] },
  { c: "A", name: "a⁻¹", d: [-1, 0] },
  { c: "b", name: "b", d: [0, 1] },
  { c: "B", name: "b⁻¹", d: [0, -1] },
];
const show = (w: string) => [...w.matchAll(/(.)\1*/g)].map(([run, c]) => c.toLowerCase() + (c === c.toLowerCase() ? (run.length > 1 ? [...String(run.length)].map((d) => "⁰¹²³⁴⁵⁶⁷⁸⁹"[+d]).join("") : "") : "⁻" + [...String(run.length)].map((d) => "⁰¹²³⁴⁵⁶⁷⁸⁹"[+d]).join(""))).join("") || "e";
const path = (w: string) => {
  let [x, y] = [0, 0];
  return "M" + P(0, 0) + [...w].map((c) => { const { d } = LETTERS.find((l) => l.c === c)!; return "L" + P((x += d[0]), (y += d[1])); }).join("");
};

/** Two relators as walks on squared paper. Points that differ by a walk become one. */
export default function Shadow() {
  const [w, setW] = useState(["aaaBABA", "aaaBBBB"]);
  const [at, setAt] = useState(0);
  const [u, v] = w.map(sums);
  const n = shadow(w[0], w[1]);
  const set = (s: string) => setW(w.map((x, i) => (i === at ? s : x)));
  const far = (s: string) => sums(s).some((k, i) => Math.abs(k) > [W, H][i]);
  const add = (c: string) => {
    const s = w[at];
    const back = c === c.toLowerCase() ? c.toUpperCase() : c.toLowerCase();
    const to = s.endsWith(back) ? s.slice(0, -1) : s + c;
    if (to.length <= 14 && !far(to)) set(to);
  };
  const det = u[0] * v[1] - u[1] * v[0];
  const zero = (x: number, y: number) => {
    if (det) return (x * v[1] - y * v[0]) % det === 0 && (y * u[0] - x * u[1]) % det === 0;
    for (let i = -12; i <= 12; i++) for (let j = -12; j <= 12; j++) if (i * u[0] + j * v[0] === x && i * u[1] + j * v[1] === y) return true;
    return false;
  };
  const grid = Array.from({ length: 2 * W + 1 }, (_, i) => i - W).flatMap((x) => Array.from({ length: 2 * H + 1 }, (_, j) => [x, j - H]));
  return (
    <>
      <p>
        The word goes one square to the right for <i>a</i> and one up for <i>b</i>. If the order of the letters no longer matters, only its end counts. Choose a relator and change it. A word can have up to 14 letters, and its end must lie on the paper.
      </p>
      <Choose names={w.map((s, i) => <span key={i}><i>{show(s)}</i></span>)} at={at} on={setAt} label="The relator that you change" />
      <svg viewBox="0 0 640 390" className="art rules" role="img" aria-label={`The relators end at (${u.join(", ")}) and (${v.join(", ")}). The marked points are the elements that become e.`}>
        {det !== 0 && <path className="patch" d={`M${P(0, 0)}L${P(u[0], u[1])}L${P(u[0] + v[0], u[1] + v[1])}L${P(v[0], v[1])}Z`} />}
        {w.map((s, i) => (
          <path key={i} className={`way ${i ? "way--b" : ""}`} opacity={i === at ? 1 : 0.4} d={path(s)} />
        ))}
        {grid.map(([x, y]) => (
          <circle key={`${x},${y}`} className={zero(x, y) ? "dot" : "dot dot--pale"} cx={CX + STEP * x} cy={CY - STEP * y} r={zero(x, y) ? 6 : 2.4} />
        ))}
      </svg>
      <div className="choose">
        {LETTERS.map((l) => (
          <button key={l.c} type="button" onClick={() => add(l.c)} aria-label={`Write ${l.name}`}>
            <i>{l.name}</i>
          </button>
        ))}
        <button type="button" onClick={() => set("")}>
          Empty this word
        </button>
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "8em" } as React.CSSProperties}>
        <p>
          The sums of the exponents are ({u.map((k) => String(k).replace("-", "−")).join(", ")}) and ({v.map((k) => String(k).replace("-", "−")).join(", ")}). The large points become <i>e</i>.
        </p>
        <p className="big">{n === Infinity ? "The shadow is infinite, and so is the group." : `The shadow has ${n} element${n > 1 ? "s" : ""}.`}</p>
        <p>{n === Infinity ? "" : n === 1 ? "Does it follow that the group is trivial?" : `The group itself has at least ${n} elements. It may have many more.`}</p>
      </div>
    </>
  );
}
