"use client";

import { Fraunces } from "next/font/google";
import { useEffect, useState } from "react";
import { COMMA, frequency, height, NAMES, within } from "../../lib/days/fifths";
import { Stage, type PostProps } from "./Stage";
import { pluck } from "./tones";

const display = Fraunces({ subsets: ["latin"], style: ["normal", "italic"], variable: "--day-display", preload: false });
const R = 300;
/** Once round is an octave. The first note is at the top. */
const at = (cents: number, r = R): [number, number] => {
  const turn = (2 * Math.PI * within(cents)) / 1200;
  return [+(r * Math.sin(turn)).toFixed(2), +(-r * Math.cos(turn)).toFixed(2)];
};

export default function Fifths({ post }: PostProps) {
  const [n, setN] = useState(0);
  const [running, setRunning] = useState(false);
  const [share, setShare] = useState(0);
  const note = (k: number) => frequency(within(height(k, share)));
  const step = () => {
    // The second note is a fifth above the first, also where the circle passes the octave.
    pluck([note(n), (note(n) * note(1)) / note(0)], 0.16);
    setN(n + 1);
  };
  useEffect(() => {
    if (!running) return;
    if (n >= 12) return setRunning(false);
    const wait = setTimeout(step, n ? 420 : 0);
    return () => clearTimeout(wait);
  });
  const left = COMMA * (1 - share);
  const end = frequency(height(12, share) - 8400);
  const told =
    n === 0
      ? ""
      : n < 12
        ? `${n} ${n === 1 ? "fifth" : "fifths"}: from ${NAMES[0]} to ${NAMES[n]}.`
        : left < 0.05
          ? "The star is closed. Every fifth is now a little narrower than a pure one, by about a fiftieth of a semitone."
          : `Twelve fifths, and the last note is too high, by ${left.toFixed(1)} hundredths of a semitone.`;
  return (
    <Stage
      post={post}
      className={display.variable}
      art={
        <svg className="fifths" viewBox="-400 -400 800 800" role="img" aria-label={`A circle on which once round is an octave. ${n} steps of a fifth, drawn as strings.${n === 12 && left > 0.05 ? " The last one ends beside the point where the first began." : ""}`}>
          {[388, 372, 330].map((r) => <circle key={r} className="fifths__rim" r={r} />)}
          {Array.from({ length: 12 }, (_, k) => {
            const [a, b] = [at(k * 100, 330), at(k * 100, 341)];
            return <path key={k} className="fifths__rim" d={`M${a.join(" ")}L${b.join(" ")}`} />;
          })}
          {Array.from({ length: 12 - n }, (_, i) => n + i).map((k) => (
            <path key={k} className="fifths__string is-to-come" d={`M${at(height(k, share)).join(" ")}L${at(height(k + 1, share)).join(" ")}`} />
          ))}
          {Array.from({ length: n }, (_, k) => (
            <path key={k} className="fifths__string" d={`M${at(height(k, share)).join(" ")}L${at(height(k + 1, share)).join(" ")}`} />
          ))}
          {n === 12 && left > 0.05 && <path className="fifths__gap" d={`M0 0L${at(0, 326).join(" ")}A326 326 0 0 1 ${at(height(12, share), 326).join(" ")}Z`} />}
          {Array.from({ length: n + 1 }, (_, k) => {
            const [x, y] = at(height(k, share));
            const [tx, ty] = at(height(k, share), 356);
            const last = k === 12;
            return (
              <g key={k}>
                <circle className={k === 0 || last ? "is-end" : ""} cx={x} cy={y} r={k === 0 || last ? 8 : 6} />
                {!last && <text x={tx} y={ty + 8} textAnchor="middle">{NAMES[k]}</text>}
              </g>
            );
          })}
        </svg>
      }
    >
      <p className="stage__told" role="status">
        {told}
      </p>
      <div className="stage__acts">
        {n < 12 ? (
          <>
            <button type="button" className="is-main" disabled={running} onClick={step}>
              {n ? "The next fifth" : "Play a fifth"}
            </button>
            <button type="button" disabled={running} onClick={() => setRunning(true)}>
              All twelve
            </button>
          </>
        ) : (
          <>
            <button type="button" className="is-main" onClick={() => pluck([frequency(0), end], 0, 4)}>
              First and last together
            </button>
            <button type="button" onClick={() => pluck([frequency(0), note(1)], 0, 4)}>
              One fifth
            </button>
            <button type="button" onClick={() => (setN(0), setShare(0))}>
              Again
            </button>
          </>
        )}
      </div>
      {n === 12 && (
        <label className="stage__slide">
          Narrow the fifths
          <input type="range" min={0} max={1} step={0.01} value={share} onChange={(e) => setShare(Number(e.target.value))} />
        </label>
      )}
    </Stage>
  );
}
