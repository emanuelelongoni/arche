"use client";

import { useState } from "react";
import { Choose, Scrub, signed } from "../kit";
import { arrows, returns, run } from "./game.ts";
import "./mirrors.css";

const MOST = 14;

/** Two whole numbers, two steps, and the question whether (1, 0) comes back. */
export default function Game() {
  const [[p, q], set] = useState([1, 1]);
  const [n, go] = useState(0);
  const [first, begin] = useState(0);
  const from: [number, number] = first ? [0, 1] : [1, 0];
  const list = run(p, q, n, from);
  const back = returns(p, q);
  const e = arrows(p, q);
  const early = list.findIndex((v, i) => i > 0 && i % 2 === 0 && v.join() === from.join());
  const here = back === Infinity && early > 0 ? early : 0;
  const top = Math.max(1, ...list.flat().map(Math.abs));
  const at = ([x, y]: [number, number]): [number, number] => {
    if (!e) return [150 + (130 * x) / top, 150 - (130 * y) / top];
    const far = Math.max(...[...run(p, q, 12), ...run(p, q, 12, [0, 1])].map(([u, v]) => Math.hypot(u * e[0][0] + v * e[1][0], v * e[1][1])));
    return [150 + (125 * (x * e[0][0] + y * e[1][0])) / far, 150 - (125 * y * e[1][1]) / far];
  };
  const change = (a: number, b: number) => (set([a, b]), go(0));
  const say = ([x, y]: [number, number]) => `(${signed(x)}, ${signed(y)})`;
  return (
    <div className="duo">
      <svg viewBox="0 0 300 300" className="art art--square game" role="img" aria-label={`The pairs ${list.map(say).join(", ")}`}>
        <path className="game__axis" d="M10 150H290M150 10V290" />
        {!e && list.slice(1).map((v, i) => <path key={i} className="game__way" d={`M${at(list[i]).join(" ")}L${at(v).join(" ")}`} />)}
        {list.map((v, i) => (
          <g key={i} className={i === list.length - 1 ? "game__pair game__pair--now" : "game__pair"}>
            {e && <path d={`M150 150L${at(v).join(" ")}`} />}
            <circle cx={at(v)[0]} cy={at(v)[1]} r={i === list.length - 1 ? 7 : 4.5} />
          </g>
        ))}
      </svg>
      <div>
        <p>
          <i>p</i> = <Scrub value={p} min={0} max={5} label="p" on={(v) => change(v, q)} />, <i>q</i> = <Scrub value={q} min={0} max={5} label="q" on={(v) => change(p, v)} />
        </p>
        <Choose names={["(1, 0)", "(0, 1)"]} at={first} on={(i) => (begin(i), go(0))} label="The beginning" />
        <div className="choose">
          <button type="button" disabled={n >= MOST || n >= back || here > 0} onClick={() => go(n + 1)}>{n % 2 ? <>Replace <i>x</i> by <i>qy</i> − <i>x</i></> : <>Replace <i>y</i> by <i>px</i> − <i>y</i></>}</button>
          <button type="button" disabled={!n} onClick={() => go(0)}>Begin again</button>
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p>{list.map(say).join(", ")}</p>
          {n >= back ? <p>After <b>{back}</b> steps the pair is back, and from here on everything repeats. The same holds for the other beginning.</p> : n > 0 && n % 2 === 1 && list[n].join() === from.join() ? <p>The pair is {say(from)} again, but now it is the turn of the other step.</p> : here ? <p>From {say(from)} the game is back after {here} steps. Try the other beginning.</p> : n >= MOST ? <p>After {MOST} steps it has not come back. Is there a reason why it never will?</p> : null}
        </div>
      </div>
    </div>
  );
}
