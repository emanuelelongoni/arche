"use client";

import { Fragment, useState } from "react";
import { quiz, type Button } from "./lamps";
import "./lamps.css";

const STATES = ["red", "blue", "dark", "gold"];
const LIT = [0, 1, 3, 2];
const BUTTONS = ["the red button", "the blue button"];
const Bulb = ({ s }: { s: number }) => <b className="bulb" data-lit={LIT[s]} role="img" aria-label={STATES[s]} />;

/** A lamp of two buttons to be wired by the reader, so that the first press wins. It opens as a lamp in which the last one does. */
export default function OwnLamp() {
  const [wires, set] = useState<Button[]>([[0, 0], [1, 1]]);
  const n = wires[0].length;
  const wrong = quiz(wires);
  const turn = (b: number, x: number) => set(wires.map((w, i) => (i === b ? w.map((y, k) => (k === x ? (y + 1) % n : y)) : w)));
  // Where the lamp works there is a state from which the two buttons lead to different ones.
  const start = wires[0].findIndex((y, x) => y !== wires[1][x]);
  const way = wrong === null ? { x: start, f: 0, g: 1 } : wrong === "same" ? null : wrong;
  const one = way && wires[way.f][way.x];
  const two = way && wires[way.g][one!];
  return (
    <>
      <p>Press a place of the table to change where a button leads. Wire the lamp so that the first press wins.</p>
      <div className="duo">
        <div>
          <div className="lampwork lampwork--states">
            <span>state</span>
            {BUTTONS.map((b) => (
              <span key={b}>{b} leads to</span>
            ))}
            {wires[0].map((_, x) => (
              <Fragment key={x}>
                <span>
                  <Bulb s={x} />
                  <br />
                  {STATES[x]}
                </span>
                {wires.map((w, b) => (
                  <button key={b} type="button" aria-label={`From ${STATES[x]}, ${BUTTONS[b]} leads to ${STATES[w[x]]}`} onClick={() => turn(b, x)}>
                    <Bulb s={w[x]} />
                    <small>{STATES[w[x]]}</small>
                  </button>
                ))}
              </Fragment>
            ))}
          </div>
          <div className="hands__acts">
            {n < 4 && (
              <button type="button" className="drill__link" onClick={() => set(wires.map((w) => [...w, n]))}>
                Give the lamp one more state
              </button>
            )}
            {n > 2 && (
              <button type="button" className="drill__link" onClick={() => set(wires.map((w) => w.slice(0, -1).map((y) => (y === n - 1 ? 0 : y))))}>
                Take the last state away
              </button>
            )}
          </div>
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">{wrong === null ? "The first press wins." : wrong === "same" ? "The two buttons do the same." : "A second press still counts."}</p>
          {way ? (
            <>
              <div className="pressed">
                <Bulb s={way.x} />
                <i>{way.f ? "blue" : "red"} →</i>
                <Bulb s={one!} />
                <i>{way.g ? "blue" : "red"} →</i>
                <Bulb s={two!} />
              </div>
              <p>
                {wrong === null
                  ? `From ${STATES[way.x]} the two buttons lead to different states, and whatever one presses then, nothing changes any more.`
                  : `From ${STATES[way.x]}, ${BUTTONS[way.f]} leads to ${STATES[one!]}. Then ${way.f === way.g ? "the same button" : BUTTONS[way.g]} leads on to ${STATES[two!]}. In the quiz it must change nothing.`}
              </p>
            </>
          ) : (
            <p>A second press changes nothing, as it should. But from every state both buttons lead to the same one, so nobody can see who was first.</p>
          )}
        </div>
      </div>
    </>
  );
}
