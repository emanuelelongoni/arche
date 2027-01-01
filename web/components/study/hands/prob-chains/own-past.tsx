"use client";

import { useState } from "react";
import { dec } from "../numbers";
import { chance } from "./chains";
import "./chains.css";

/** Heads: everybody to room 1 (0). Tails: change. The first heads decides both ways of stopping. */
const toss = (r: () => number) => r() < 0.5;
/** The same tosses put into the two orders, for two rooms. */
export default function OwnPast() {
  const [seed, set] = useState(24);
  const [k, go] = useState(1);
  const [batch, more] = useState(0);
  const r = chance(seed), list = Array.from({ length: k }, () => toss(r));
  let odd = 0;
  for (let b = 1; b <= batch; b++) { const s = chance(9000 + b); for (let i = 0; i < 1000; i++) { let n = 1; while (!toss(s)) n++; if (n % 2) odd++; } }
  const draw = (maps: boolean[], fresh: number, y0: number) => {
    let at = [0, 1];
    const dx = Math.min(70, 340 / maps.length), y = (s: number) => y0 + 46 * s, x0 = 40;
    const parts = maps.map((h, i) => {
      const to = at.map((s) => (h ? 0 : 1 - s)), el = (
        <g key={i}>
          <text className="ch-text" style={{ fontWeight: i === fresh ? 700 : 400 }} x={x0 + dx * (i + 0.5)} y={y0 - 14}>{h ? "h" : "t"}</text>
          {[0, 1].map((s) => <path key={s} className="ch-axis" d={`M${x0 + dx * i} ${y(s)}L${x0 + dx * (i + 1)} ${y(h ? 0 : 1 - s)}`} />)}
          {at.map((s, w) => <path key={w} className={w ? "ch-b" : "ch-a"} strokeDasharray={w && at[0] === at[1] ? "6 6" : undefined} d={`M${x0 + dx * i} ${y(s)}L${x0 + dx * (i + 1)} ${y(to[w])}`} />)}
        </g>
      );
      at = to;
      return el;
    });
    return { end: at, el: <g>{[0, 1].map((s) => <text key={s} className="ch-text" x={20} y={y(s) + 5}>{s + 1}</text>)}{parts}{at.map((s, w) => <circle key={w} className={w ? "ch-fb" : "ch-fa"} cx={x0 + dx * maps.length} cy={y(s)} r={w ? 4 : 7} />)}</g> };
  };
  const on = draw(list, k - 1, 36), past = draw([...list].reverse(), 0, 146), one = on.end[0] === on.end[1];
  return (
    <>
      <svg viewBox="0 0 410 210" className="art ch-mid" role="img" aria-label={`Tosses ${list.map((h) => (h ? "heads" : "tails")).join(", ")}. New toss at the end: the walkers are in the rooms ${on.end.map((s) => s + 1).join(" and ")}. New toss at the beginning: ${past.end.map((s) => s + 1).join(" and ")}.`}>{on.el}{past.el}</svg>
      <div className="ch-do">
        <button type="button" className="btn" disabled={k >= 14} onClick={() => go(k + 1)}>One more toss</button>
        <button type="button" className="btn" onClick={() => { set(seed + 1); go(1); }}>Begin again</button>
      </div>
      <p aria-live="polite">Above, the new toss (bold) comes at the end: {one ? `both are in room ${on.end[0] + 1}` : "they are in different rooms"}. Below, it comes at the beginning: {one ? `both are in room ${past.end[0] + 1}` : "they are in different rooms"}. {one ? (k < 14 ? "Toss again and see whether the upper answer changes. The lower one never will." : "This run ends here.") : ""}</p>
      <div className="ch-do"><button type="button" className="btn" disabled={batch >= 20} onClick={() => more(batch + 1)}>{batch ? "Another thousand trials" : "A thousand trials, each up to the first meeting"}</button></div>
      <p aria-live="polite">{batch ? `Room 1 in ${batch} thousand trials: 100 percent if new tosses come at the end, ${dec(odd / (10 * batch), 1)} percent if they come at the beginning.` : ""}</p>
    </>
  );
}
