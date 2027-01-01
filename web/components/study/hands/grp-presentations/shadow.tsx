"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { shadow, sums } from "./groups";
import "./presentations.css";

const [CX, CY] = [320, 195];
const [W, H] = [10, 6];
const gcd = (a: number, b: number): number => (b ? gcd(b, a % b) : Math.abs(a));
const LETTERS = [
  { c: "a", name: "a", d: [1, 0] },
  { c: "A", name: "a⁻¹", d: [-1, 0] },
  { c: "b", name: "b", d: [0, 1] },
  { c: "B", name: "b⁻¹", d: [0, -1] },
];
const show = (w: string) => [...w.matchAll(/(.)\1*/g)].map(([run, c]) => c.toLowerCase() + (c === c.toLowerCase() ? (run.length > 1 ? [...String(run.length)].map((d) => "⁰¹²³⁴⁵⁶⁷⁸⁹"[+d]).join("") : "") : "⁻" + [...String(run.length)].map((d) => "⁰¹²³⁴⁵⁶⁷⁸⁹"[+d]).join(""))).join("") || "e";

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
  // The squares become smaller if the fourth corner of the parallelogram would lie outside the paper.
  const STEP = 30 / (det ? Math.max(1, Math.abs(u[0] + v[0]) / W, Math.abs(u[1] + v[1]) / H) : 1);
  const [GW, GH] = [Math.floor((30 * W) / STEP + 1e-9), Math.floor((30 * H) / STEP + 1e-9)];
  const P = (x: number, y: number) => `${CX + STEP * x} ${CY - STEP * y}`;
  const path = (s: string) => {
    let [x, y] = [0, 0];
    return "M" + P(0, 0) + [...s].map((c) => { const { d } = LETTERS.find((l) => l.c === c)!; return "L" + P((x += d[0]), (y += d[1])); }).join("");
  };
  const zero = (x: number, y: number) => {
    if (det) return (x * v[1] - y * v[0]) % det === 0 && (y * u[0] - x * u[1]) % det === 0;
    // Both walks end on one line. Its points that count are the multiples of the greatest common divisor.
    const s = u[0] || u[1] ? u : v, g = gcd(s[0], s[1]);
    if (!g) return !x && !y;
    const p = [s[0] / g, s[1] / g], along = (q: number[]) => (p[0] ? q[0] / p[0] : q[1] / p[1]), k = along([x, y]);
    return x === k * p[0] && y === k * p[1] && k % gcd(along(u), along(v)) === 0;
  };
  const grid = Array.from({ length: 2 * GW + 1 }, (_, i) => i - GW).flatMap((x) => Array.from({ length: 2 * GH + 1 }, (_, j) => [x, j - GH]));
  return (
    <>
      <p>
        The word goes one square to the right for <i>a</i> and one up for <i>b</i>. If the order of the letters no longer matters, only its end counts. Choose a relator and change it. Each word can have up to 14 letters. Its end must stay within 10 squares to the left or right of the beginning and within 6 squares above or below it, even when the squares are drawn smaller.
      </p>
      <Choose names={w.map((s, i) => <span key={i}><i>{show(s)}</i></span>)} at={at} on={setAt} label="The relator that you change" />
      <svg viewBox="0 0 640 390" className="art rules" role="img" aria-label={`The relators end at (${u.join(", ")}) and (${v.join(", ")}). The marked points are the elements that become e.`}>
        {det !== 0 && <path className="patch" d={`M${P(0, 0)}L${P(u[0], u[1])}L${P(u[0] + v[0], u[1] + v[1])}L${P(v[0], v[1])}Z`} />}
        {w.map((s, i) => (
          <path key={i} className={`way ${i ? "way--b" : ""}`} opacity={i === at ? 1 : 0.4} d={path(s)} />
        ))}
        {grid.map(([x, y]) => (
          <circle key={`${x},${y}`} className={zero(x, y) ? "dot" : "dot dot--pale"} cx={CX + STEP * x} cy={CY - STEP * y} r={((zero(x, y) ? 6 : 2.4) * STEP) / 30} />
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
        <p>{n === Infinity ? "" : n === 1 ? "Does it follow that the group is trivial?" : `So the group has at least ${n} elements. Other groups with the same shadow can be larger.`}</p>
      </div>
    </>
  );
}
