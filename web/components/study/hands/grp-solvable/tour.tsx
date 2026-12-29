"use client";

import { useState, type CSSProperties } from "react";
import { mul, one, plan, same, show, type Perm } from "./perm";
import { Shelf } from "./shelf";

// Who walks takes the list from its end, because in a product the factor on the right acts first.
const TOUR = plan(2, 1, [1, 2, 3]).reverse();

/** Sixteen visits to four switches, block by block. */
export default function Tour() {
  const [on, set] = useState([true, true, true, true]);
  const [step, go] = useState(0);
  const after = (k: number) => TOUR.slice(0, k).reduce<Perm>((p, v) => (on[v.room - 1] ? mul(v.turn, p) : p), one(5));
  const now = after(step);
  const last = TOUR[step - 1];
  const all = on.every(Boolean);
  return (
    <>
      <div className="gs-list" role="group" aria-label="The switches">
        {on.map((v, i) => (
          <button key={i} type="button" aria-pressed={v} onClick={() => set(on.map((w, j) => (j === i ? !w : w)))}>
            Room {i + 1}: {v ? "on" : "off"}
          </button>
        ))}
      </div>
      <label className="gs-row">
        <span>Visit {step}</span>
        <input type="range" min={0} max={16} value={step} onChange={(e) => go(+e.target.value)} />
      </label>
      <Shelf turned={now} />
      <div className="duo__say" aria-live="polite" style={{ "--say": "8em" } as CSSProperties}>
        <p>{last ? `Visit ${step}: room ${last.room}, ${on[last.room - 1] ? `on, so ${show(last.turn)}` : "off, so nothing"}.` : "The books stand in order. Begin the tour."}</p>
        {step === 16 && <p className="big">{same(now, one(5)) ? "The books are back. A switch is off." : "The books have moved. All switches are on."}</p>}
      </div>
      <p>The shelf after each block of four visits{all ? "" : ", with these switches"}:</p>
      <div className="gs-list">
        {[4, 8, 12, 16].map((k) => (
          <Shelf key={k} turned={after(k)} small />
        ))}
      </div>
    </>
  );
}
