"use client";

import { useState, type CSSProperties } from "react";
import { Choose } from "../kit";
import { PATTERNS, carries, name, tick, walk } from "./small";
import "./linear.css";

const [W, H] = [460, 420];
const RAD = 150;
const LAMPS = ["first", "second", "third"];
const spot = (i: number, n: number) => {
  const a = (2 * Math.PI * i) / n - Math.PI / 2;
  const r = n === 1 ? 0 : RAD;
  return [Math.round(W / 2 + r * Math.cos(a)), Math.round(H / 2 + r * Math.sin(a))];
};

function Pattern({ v, x, y, now }: { v: number[]; x: number; y: number; now: boolean }) {
  return (
    <g transform={`translate(${x} ${y})`}>
      {now && <rect className="slab" x={-42} y={-20} width={84} height={40} rx={20} />}
      {v.map((on, i) => (
        <circle key={i} className="lamp" data-on={on === 1} cx={(i - 1) * 23} r={9} />
      ))}
    </g>
  );
}

/** Three lamps with a rule of the reader's own: which old lamps decide about the new one? */
export default function OwnLamps() {
  const [rule, set] = useState([1, 1, 0]);
  const [now, go] = useState([0, 0, 1]);
  const [from, start] = useState([0, 0, 1]);
  const { seen, back } = walk(rule, from);
  const lit = PATTERNS.filter((v) => carries(rule, v));
  const all = seen.length === 7 && back === 0;
  const heard = LAMPS.filter((_, i) => rule[i]);
  const begin = (v: number[]) => {
    start(v);
    go(v);
  };
  const n = seen.length;
  return (
    <>
      <p>Make a rule of your own. All lamps move one place to the left. Which of the old lamps decide about the new one? It is on exactly if an odd number of those is on.</p>
      <div className="lamps" role="group" aria-label="The old lamps that decide">
        {LAMPS.map((l, i) => (
          <label key={l}>
            <input
              type="checkbox"
              checked={rule[i] === 1}
              onChange={() => {
                set(rule.map((x, j) => (j === i ? 1 - x : x)));
                begin(from);
              }}
            />{" "}
            the {l}
          </label>
        ))}
      </div>
      <Choose names={PATTERNS.slice(1).map(name)} at={PATTERNS.findIndex((v) => name(v) === name(from)) - 1} on={(i) => begin(PATTERNS[i + 1])} label="The pattern to begin with" />
      <div className="duo duo--even">
        <svg viewBox={`0 0 ${W} ${H}`} className="art art--square" role="img" aria-label={`From ${seen.map(name).join(" to ")}, and then back to ${name(seen[back])}`}>
          {seen.map((_, i) => {
            const j = i + 1 < n ? i + 1 : back;
            const [x, y] = spot(i, n);
            if (i === j) return <path key={i} className="hop hop-a" d={`M${x - 14} ${y - 22}C${x - 44} ${y - 78} ${x + 44} ${y - 78} ${x + 14} ${y - 24}m-1 -11l1 11l10 -5`} />;
            const [u, v] = spot(j, n);
            const l = Math.hypot(u - x, v - y);
            const [p, q] = [(u - x) / l, (v - y) / l];
            const c = Math.min(46, l * 0.36);
            // two patterns that go to each other: their arrows lie side by side
            const [ox, oy] = n === 2 || (i === n - 1 && back === n - 2) || (i === n - 2 && back === n - 2) ? [-q * 9, p * 9] : [0, 0];
            const [a, b, e, f] = [x + p * c + ox, y + q * c + oy, u - p * c + ox, v - q * c + oy];
            return <path key={i} className="hop hop-a" d={`M${a.toFixed(1)} ${b.toFixed(1)}L${e.toFixed(1)} ${f.toFixed(1)}M${(e - 9 * p + 5 * q).toFixed(1)} ${(f - 9 * q - 5 * p).toFixed(1)}L${e.toFixed(1)} ${f.toFixed(1)}L${(e - 9 * p - 5 * q).toFixed(1)} ${(f - 9 * q + 5 * p).toFixed(1)}`} />;
          })}
          {seen.map((v, i) => {
            const [x, y] = spot(i, n);
            return <Pattern key={i} v={v} x={x} y={y} now={name(v) === name(now)} />;
          })}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "17em" } as CSSProperties}>
          <p className="big">
            {lit.length} invertible {lit.length === 1 ? "matrix commutes" : "matrices commute"} with your rule.
          </p>
          <p>
            {heard.length ? `The new lamp listens to the ${heard.join(" and the ")}.` : "The new lamp is always off."} From {name(from)} you meet {n} pattern{n === 1 ? "" : "s"}
            {n === 1 ? ", for this one stays as it is." : back ? `, and you never come back to ${name(from)}.` : " and come back."}{" "}
            {carries(rule, from) ? `The first three of them span all patterns, so a commuting matrix is known from what it does to ${name(from)}.` : `They do not span all patterns. Some matrix other than 0 commutes with your rule and sends ${name(from)} to 000. So this pattern alone does not tell what a commuting matrix does.`}
          </p>
          <p>{all ? "The walk meets every pattern with some light. So the commuting invertible matrices are the ticks themselves." : `These patterns have images that span everything: ${lit.map(name).join(", ")}. There are as many commuting invertible matrices.`}</p>
        </div>
      </div>
      <p className="hands__acts">
        <button type="button" className="drill__link" onClick={() => go(tick(rule, now))}>
          Tick
        </button>
      </p>
    </>
  );
}
