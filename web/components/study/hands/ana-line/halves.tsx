"use client";

import { useMemo, useState } from "react";
import { Choose } from "../kit";
import { about, dec } from "../numbers";
import { ROWS, end, nest, selected, type Exact, type Half } from "./halving-row";
import "./line.css";

const [L, S, MOST] = [30, 900, 7];
const X = (x: number) => L + x * S;
const say = ([p, q]: Exact) => (q === 1 ? String(p) : `${p}/${q}`);
/** The fraction, and a decimal number that is close to it if the denominator is large. */
const close = (e: Exact) => say(e) + (e[1] > 9 && about(e[0] / e[1], 3).startsWith("about") ? ` ≈ ${dec(e[0] / e[1], 3)}` : "");

/** The reader halves again and again, and keeps a half with infinitely many terms, or finds out what happens otherwise. */
export default function Halves() {
  const [i, setI] = useState(0);
  const [halves, setHalves] = useState<Half[]>([]);
  const row = ROWS[i];
  const all = nest(halves);
  const [u, v] = all.at(-1)!;
  const m = (u + v) / 2;
  const dead = row.count(u, v) < Infinity;
  const [left, right] = [row.count(u, m), row.count(m, v)];
  const numbers = useMemo(() => selected(row, halves), [row, halves]);
  const terms = useMemo(() => Array.from({ length: 200 }, (_, n) => row.x(n + 1)), [row]);
  const how = (n: number) => (n === Infinity ? "infinitely many terms" : n === 0 ? "no term" : n === 1 ? "one term" : `${n} terms`);
  const picked = numbers.map((n) => row.x(n));
  return (
    <>
      <p>Choose a sequence. Then choose halves, one after the other. You may choose badly.</p>
      <Choose names={ROWS.map((r) => r.name)} at={i} on={(k) => (setI(k), setHalves([]))} label="The sequence" />
      <p>{row.rule} The marks show the first 200 terms.</p>
      <svg viewBox={`0 0 960 ${120 + MOST * 26}`} className="art" role="img" aria-label={`The interval from ${u} to ${v}, after ${halves.length} halvings`}>
        <path className="axis" d={`M${X(0)} 60H${X(1)}`} />
        <path className="term" d={terms.map((x) => `M${X(x).toFixed(1)} 42V60`).join("")} />
        {picked.map((x, k) => (
          <circle key={k} className="found" cx={X(x)} cy={34} r={6} />
        ))}
        {all.map(([a, b], k) => (
          <path key={k} className={k === halves.length ? (dead ? "nest nest-dead" : "nest nest-now") : "nest"} d={`M${X(a)} ${84 + k * 26}H${X(b)}`} />
        ))}
        <text x={X(0)} y={24}>
          0
        </text>
        <text x={X(1)} y={24}>
          1
        </text>
      </svg>
      <p className="hands__acts">
        <button type="button" className="drill__link" disabled={dead || halves.length === MOST} onClick={() => setHalves([...halves, 0])}>
          Keep the left half
        </button>
        <button type="button" className="drill__link" disabled={dead || halves.length === MOST} onClick={() => setHalves([...halves, 1])}>
          Keep the right half
        </button>
        <button type="button" className="drill__link" disabled={!halves.length} onClick={() => setHalves(halves.slice(0, -1))}>
          One step back
        </button>
      </p>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9.6em" } as React.CSSProperties}>
        {dead ? (
          <>
            <p className="big">This half contains only {how(row.count(u, v))}.</p>
            <p>So the selection cannot go on for ever here. Go one step back. The other half contains infinitely many.</p>
          </>
        ) : (
          <>
            <p className="big">
              From {say(end(u))} to {say(end(v))} there are infinitely many terms.
            </p>
            {halves.length < MOST ? (
              <p>
                {left === Infinity && right === Infinity ? "Both halves of it contain infinitely many. You are free." : `The left half contains ${how(left)}, and the right half ${how(right)}.`}
              </p>
            ) : (
              <p>The page stops here. If you went on for ever, always with infinitely many terms, just one point would lie in all your intervals. {i === 1 ? "For this sequence it is always 0." : "Begin again with other halves, and it may be another one."}</p>
            )}
          </>
        )}
        {picked.length > 0 && !dead && (
          <p>
            Selected, one from each half and always a later one: {numbers.map((n, k) => (
              <span key={k}>
                {k > 0 && ", "}
                <i>x</i>
                <sub>{n}</sub> = {close(row.exact(n))}
              </span>
            ))}
            .
          </p>
        )}
      </div>
    </>
  );
}
