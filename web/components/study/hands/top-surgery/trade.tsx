"use client";

import { useState, type CSSProperties } from "react";
import { Say } from "./say";
import { CURVES, HIGH, HOLES, RIM, SAYS, TRADES, WIDE, now, trade, why } from "./walks";
import "./walks.css";

const START = TRADES.map(() => false);
const ORDINAL = ["first", "second", "third", "fourth"];

/** Two tangled laws and two empty ones. The reader trades one curve after the other, and each time the others decide whether that is allowed. */
export default function Trade() {
  const [done, set] = useState(START);
  const [last, tell] = useState<{ i: number; allowed: boolean; because: string } | null>(null);
  const laws = now(done);
  const over = done.every(Boolean);
  const press = (i: number) => {
    const t = trade(done, i);
    set(t.done);
    tell({ i, allowed: t.allowed, because: why(t.rest) });
  };

  return (
    <>
      <div className="stakes" role="group" aria-label="The four curves">
        {laws.map((l, i) => (
          <button key={i} type="button" className={last?.i === i ? (last.allowed ? "stake stake--new" : "stake stake--no") : "stake"} onClick={() => press(i)}>
            <svg viewBox={`0 0 ${WIDE} ${HIGH}`} aria-hidden="true">
              <rect className="holed__ground" width={WIDE} height={HIGH} rx={30} />
              {HOLES.map(([x, y]) => (
                <circle key={x} className="holed__hole" cx={x} cy={y} r={RIM} />
              ))}
              <path className="holed__walk" d={`M${CURVES[l].join("L")}Z`} />
            </svg>
            <span className="stake__law">
              <Say of={SAYS[l]} />
            </span>
          </button>
        ))}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9.5em" } as CSSProperties}>
        {last ? (
          <>
            <p className="big">
              {!last.allowed ? `The ${ORDINAL[last.i]} curve cannot be spared.` : over ? "Both tangled laws are gone." : `The ${ORDINAL[last.i]} curve is traded.`}
            </p>
            <p>
              {last.allowed ? "Look at the three others. " : "Look at the three others alone. "}
              <Say of={last.because} />
              {last.allowed ? " So without this curve every loop can be pulled together, and it could be exchanged for any other. The space is the same as before, if the new curve has the right one of its two twists." : " So nobody says that this curve can be deformed into another one."}
            </p>
            {over && <p>What is left would look just the same for any other two laws in two letters that leave only the trivial group, up to the four twists. There are at most sixteen such spaces.</p>}
          </>
        ) : (
          <>
            <p className="big">Press a curve to trade it.</p>
            <p>The tangled curves shall become small circles that say nothing. The small circles can become walks around a hole.</p>
          </>
        )}
      </div>
      <p className="hands__acts">
        <button
          type="button"
          className="drill__link"
          disabled={!last}
          onClick={() => {
            set(START);
            tell(null);
          }}
        >
          Begin again
        </button>
      </p>
    </>
  );
}
