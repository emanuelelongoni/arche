"use client";

import { useState, type KeyboardEvent } from "react";
import { planFor, press } from "../../lib/days/lamps";
import { Stage, type PostProps } from "./Stage";

const dark = (n: number) => Array<number>(n * n).fill(0);
/** Who lives there: outlines in some of the windows, seen when there is light. */
const INSIDE = [
  "M8 40V26q0-6 5-6t5 6v14zM10 15a3.5 3.5 0 1 1 7 0a3.5 3.5 0 1 1-7 0",
  "",
  "M22 40v-7h12v7zM28 33q-9-3-8-12q7 1 8 9q0-10 8-12q1 9-8 15",
  "",
  "M14 40q-3-9 3-13l-1-6l4 3h4l4-3l-1 6q6 4 2 13zM30 38q7 0 5-9",
  "M20 0v9m-7 8q0-8 7-8t7 8z",
  "",
];
export default function Lamps({ post }: PostProps) {
  const [n, setN] = useState(4);
  const [state, setState] = useState(() => dark(4));
  const [count, setCount] = useState(0);
  const [helped, setHelped] = useState(false);
  const all = state.every(Boolean);
  const plan = helped && !all ? planFor(n, state) : null;
  const begin = (size: number) => {
    setN(size);
    setState(dark(size));
    setCount(0);
    setHelped(false);
  };
  const move = (e: KeyboardEvent<HTMLDivElement>) => {
    const by = { ArrowLeft: -1, ArrowRight: 1, ArrowUp: -n, ArrowDown: n }[e.key];
    const windows = [...e.currentTarget.querySelectorAll("button")];
    const to = by && windows[windows.indexOf(document.activeElement as HTMLButtonElement) + by];
    if (to) e.preventDefault(), to.focus();
  };
  return (
    <Stage
      post={post}
      className={all ? "is-lit" : ""}
      art={
        <>
          <svg className="skyline" viewBox="0 0 1440 700" preserveAspectRatio="xMidYMax slice" aria-hidden="true">
            <circle cx="620" cy="118" r="34" fill="#f3e3b8" />
            <circle cx="634" cy="110" r="30" fill="#20294a" />
            <g fill="#e9e4f5">
              {[[90, 60], [210, 150], [330, 48], [420, 210], [505, 92], [730, 66], [780, 190], [150, 250], [560, 250], [1380, 80], [1400, 230], [280, 300]].map(([x, y]) => (
                <circle key={x} cx={x} cy={y} r={1 + (x % 3) * 0.5} />
              ))}
            </g>
            <path d="M0 700V470L60 430L120 470V500H180V380H300V360H330V380H360V520L430 480L500 520V440H610V410L660 370L710 410V540H1440V700Z" fill="#1a203a" />
            <g fill="#e0a95a" opacity=".75">
              <path d="M205 410h14v20h-14zM205 450h14v20h-14zM262 410h14v20h-14zM630 440h12v18h-12zM540 470h12v18h-12z" />
            </g>
          </svg>
          <div className="house">
          <svg className="house__roof" viewBox="0 0 400 74" preserveAspectRatio="none" aria-hidden="true">
            <path d="M0 74L34 18H366L400 74Z" fill="#141a2c" />
            <path d="M70 18V0h26v18zM300 18V4h22v14z" fill="#0e1322" />
          </svg>
          <div className="house__front" style={{ gridTemplateColumns: `repeat(${n}, 1fr)` }} role="group" aria-label={`A house with ${n} rows of ${n} windows`} onKeyDown={move}>
            {state.map((on, i) => (
              <button
                key={`${n}.${i}`}
                type="button"
                className={plan?.[i] ? "is-next" : undefined}
                aria-pressed={!!on}
                aria-label={`Window ${(i % n) + 1} in row ${Math.floor(i / n) + 1}, ${on ? "lit" : "dark"}${plan?.[i] ? ", press this one" : ""}`}
                onClick={() => {
                  setState(press(n, state, i));
                  setCount(count + 1);
                }}
              >
                <svg viewBox="0 0 40 40" aria-hidden="true">
                  <path d={INSIDE[(i * 5 + n) % INSIDE.length]} />
                </svg>
              </button>
            ))}
          </div>
          <div className="house__street" aria-hidden="true" />
        </div>
        </>
      }
    >
      <p className="stage__told" role="status">
        {all ? `All lit, with ${count} ${count === 1 ? "press" : "presses"}${helped ? ", and some help" : ""}.` : plan ? `Press the ${plan.filter(Boolean).length} marked windows, in any order.` : count ? `${count} ${count === 1 ? "press" : "presses"}, ${state.filter(Boolean).length} of ${n * n} lit.` : ""}
      </p>
      <div className="stage__acts">
        <label>
          Size{" "}
          <select value={n} onChange={(e) => begin(Number(e.target.value))}>
            {[3, 4, 5, 6, 7].map((s) => (
              <option key={s} value={s}>
                {s} by {s}
              </option>
            ))}
          </select>
        </label>
        {count > 0 && (
          <button type="button" onClick={() => begin(n)}>
            Start again
          </button>
        )}
        {!all && !helped && (
          <button type="button" onClick={() => setHelped(true)}>
            Show me
          </button>
        )}
      </div>
    </Stage>
  );
}
