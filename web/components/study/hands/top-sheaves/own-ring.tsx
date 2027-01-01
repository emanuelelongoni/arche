"use client";

import { useState, type KeyboardEvent } from "react";
import { Choose } from "../kit";
import { flip, repair, wrong } from "./marks";
import "./sheaves.css";

const COUNT = [3, 4, 5, 6];
const at = (r: number, deg: number) => `${(170 + r * Math.sin((deg * Math.PI) / 180)).toFixed(1)} ${(170 - r * Math.cos((deg * Math.PI) / 180)).toFixed(1)}`;
const strip = (a: number, b: number) => `M${at(150, a)}A150 150 0 0 1 ${at(150, b)}L${at(88, b)}A88 88 0 0 0 ${at(88, a)}Z`;
const NUMBER = ["no", "one", "two", "three", "four", "five", "six"];

/** The reader glues a ring of strips and turns strips over. The number of joints that do not fit stays even, or stays odd. */
export default function OwnRing() {
  const [fits, glue] = useState([false, true, false]);
  const [up, turn] = useState([true, true, true]);
  const n = fits.length;
  const bad = wrong(fits);
  const over = (i: number) => {
    glue(flip(fits, i));
    turn(up.map((v, j) => (j === i ? !v : v)));
  };
  const join = (i: number) => glue(fits.map((v, j) => (j === i ? !v : v)));
  const all = () => {
    const { turned, now } = repair(fits);
    glue(now);
    turn(up.map((v, j) => (turned.includes(j) ? !v : v)));
  };
  const key = (act: () => void) => (e: KeyboardEvent) => {
    if (e.key !== "Enter" && e.key !== " ") return;
    e.preventDefault();
    act();
  };
  return (
    <>
      <p>A ring of so many strips:</p>
      <Choose
        names={COUNT}
        at={COUNT.indexOf(n)}
        on={(i) => {
          glue(Array.from({ length: COUNT[i] }, (_, j) => j > 0));
          turn(Array.from({ length: COUNT[i] }, () => true));
        }}
        label="How many strips"
      />
      <div className="duo duo--even">
        <svg viewBox="0 0 340 340" className="art art--square" role="group" aria-label="Your ring">
          {fits.map((_, i) => {
            const [a, b] = [(i * 360) / n, ((i + 1) * 360) / n];
            return (
              <g key={i} className="ply" role="button" tabIndex={0} aria-label={`Turn over strip ${i}`} aria-pressed={!up[i]} onClick={() => over(i)} onKeyDown={key(() => over(i))}>
                <path className={up[i] ? "ply__up" : "ply__down"} d={strip(a + 1, b - 1)} />
                <text x={at(119, (a + b) / 2).split(" ")[0]} y={Number(at(119, (a + b) / 2).split(" ")[1]) + 6}>
                  {i}
                </text>
              </g>
            );
          })}
          {fits.map((ok, i) => {
            const [x, y] = at(119, ((i + 1) * 360) / n).split(" ");
            const act = () => join(i);
            return (
              <g key={i} className="ply" transform={`translate(${x} ${y})`} role="button" tabIndex={0} aria-label={`Glue strips ${i} and ${(i + 1) % n} the other way`} aria-pressed={!ok} onClick={act} onKeyDown={key(act)}>
                <circle className={ok ? "glue" : "glue glue--no"} r={19} />
                <text y={6}>{ok ? "1" : "−1"}</text>
              </g>
            );
          })}
        </svg>
        <div>
          <p>Press a strip to turn it over. Press a joint to glue it the other way.</p>
          <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
            <p className="big">{bad === 0 ? "The marks fit at all joints." : `The marks do not fit at ${NUMBER[bad]} of the ${NUMBER[n]} joints.`}</p>
            <p>
              {bad === 0
                ? "So the ring has an upper side: the marked one."
                : bad % 2 === 0
                  ? "That is an even number. Turning a strip changes two joints, so it stays even. You can turn strips until all marks fit."
                  : "That is an odd number. Turning a strip changes two joints, so it stays odd and is never 0. This is a Möbius strip."}
            </p>
            <p>
              There are {2 ** n} ways to glue {NUMBER[n]} strips. {2 ** (n - 1)} of them give the plain ring, and {2 ** (n - 1)} the Möbius strip.
            </p>
          </div>
          <button type="button" className="btn btn--primary" disabled={bad === 0 || (bad === 1 && !fits[n - 1])} onClick={all}>
            Turn strips, one after the other
          </button>
        </div>
      </div>
    </>
  );
}
