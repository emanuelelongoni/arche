"use client";

import { useState, type KeyboardEvent } from "react";
import { DIGITS, STROKES, arms, cornerGate, pieceCount, shape, strokeGate, used } from "./segments";
import "./spaces.css";

const SHAPES = DIGITS.map(shape);
const AT = (c: number, w: number, h: number, x = 0, y = 0): [number, number] => [x + (c % 2) * w, y + Math.floor(c / 2) * h];
const NAMES = ["above", "above on the right", "below on the right", "below", "below on the left", "above on the left", "in the middle"];
const NUMBER = ["no", "one", "two", "three", "four", "five", "six"];
const list = (all: number[]) => (all.length < 2 ? `${all[0]}` : `${all.slice(0, -1).join(", ")} and ${all.at(-1)}`);

/** A figure of seven strokes: its gates, and the digits that are the same space. */
export default function OwnFigure() {
  const [on, put] = useState(DIGITS[4]);
  const any = on.some(Boolean);
  const corners = used(on);
  const [mine, parts] = [shape(on), any ? pieceCount(on) : 0];
  const alike = any ? SHAPES.flatMap((s, d) => (s === mine ? [d] : [])) : [];
  const free = corners.filter((c) => !cornerGate(on, c));
  const loop = on.some((v, i) => v && !strokeGate(on, i));
  const joints = corners.filter((c) => arms(on, c) === 3).length;
  const itself = DIGITS.findIndex((d) => d.join() === on.join());
  const others = alike.filter((d) => d !== itself);
  const flip = (i: number) => put(on.map((v, j) => (j === i ? !v : v)));
  return (
    <>
      <p>A figure of thin strokes, as on a clock. Press a stroke to draw it or to take it away.</p>
      <div className="duo duo--even">
        <svg viewBox="0 0 300 400" className="art art--square figure7" role="group" aria-label="Your figure">
          {STROKES.map(([a, b], i) => {
            const [p, q] = [a, b].map((c) => AT(c, 160, 160, 70, 40).join(" "));
            return (
              <g
                key={i}
                className="press"
                role="button"
                tabIndex={0}
                aria-pressed={on[i]}
                aria-label={`The stroke ${NAMES[i]}`}
                onClick={() => flip(i)}
                onKeyDown={(e: KeyboardEvent) => {
                  if (e.key !== "Enter" && e.key !== " ") return;
                  e.preventDefault();
                  flip(i);
                }}
              >
                <path className="slot__hit" style={{ strokeWidth: 40 }} d={`M${p}L${q}`} />
                <path className={`stroke${on[i] ? (strokeGate(on, i) ? " stroke--gate" : " stroke--free") : ""}`} d={`M${p}L${q}`} />
              </g>
            );
          })}
          {corners.map((c) => {
            const [x, y] = AT(c, 160, 160, 70, 40);
            return <circle key={c} cx={x} cy={y} r={cornerGate(on, c) ? 7 : 9} className={cornerGate(on, c) ? "corner--gate" : "corner--free"} style={{ pointerEvents: "none" }} />;
          })}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">
            {!any ? "The empty figure has no points." : others.length ? `${itself < 0 ? "Yours" : `The ${itself}`} is the same space as the ${others.length > 1 ? "digits " : ""}${list(others)}.` : itself >= 0 ? `No other digit is the same space as the ${itself}.` : "No digit is the same space as yours."}
          </p>
          <p>
            {!any
              ? "Draw a stroke."
              : parts > 1
                ? `It has ${NUMBER[parts]} pieces, and no walk leads from one to another. So every point is a gate.`
                : !free.length
                  ? "Every point is a gate."
                  : loop
                    ? `The points in orange are not gates. ${free.length === corners.length && on.every((v, i) => !v || !strokeGate(on, i)) ? "Here that is all of them." : "On a closed way there is always a second side to walk along."}`
                    : `${free.length === 1 ? "One point is" : `${NUMBER[free.length][0].toUpperCase()}${NUMBER[free.length].slice(1)} points are`} not gates, and they are the ends. All others are.`}
          </p>
          {any && parts === 1 && joints > 0 && (
            <p>
              At {NUMBER[joints]} {joints === 1 ? "point" : "points"} three strokes meet.
            </p>
          )}
          {alike.some((d) => d === 0 || d === 8) && <p>Neither the 0 nor the 8 has a gate. Take out two points: the 0 never falls into more than two pieces. The 8 can fall into three.</p>}
        </div>
      </div>
      <div className="display" role="group" aria-label="The digits">
        {DIGITS.map((d, i) => (
          <button key={i} type="button" aria-label={`Begin with the ${i}`} data-same={alike.includes(i) || undefined} onClick={() => put(d)}>
            <svg viewBox="-8 -8 66 116">
              <path d={STROKES.flatMap(([a, b], j) => (d[j] ? [`M${AT(a, 50, 50).join(" ")}L${AT(b, 50, 50).join(" ")}`] : [])).join("")} />
            </svg>
          </button>
        ))}
      </div>
    </>
  );
}
