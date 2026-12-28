"use client";

import { useState } from "react";
import { Scrub, signed } from "../kit";
import { dec } from "../numbers";
import { pushed } from "./series";
import "./series.css";

const tidy = (v: number) => (Number.isInteger(v) ? signed(v) : dec(v, 2));

/** A rule with a push, the sequence that stands still, and the reader's sequence seen from there. */
export default function Push() {
  const [{ a, c, d }, set] = useState({ a: 2, c: 3, d: -2 });
  const s = pushed(a, c, d, 7);
  const p = c === 1 ? (d ? null : a) : d / (1 - c);
  return (
    <>
      <p>
        Begin with <Scrub value={a} min={-9} max={9} px={18} label="The first term" on={(v) => set({ a: v, c, d })} />. Then always multiply by <Scrub value={c} min={-3} max={4} px={24} label="The factor" on={(v) => set({ a, c: v, d })} /> and add <Scrub value={d} min={-9} max={9} px={18} label="The push" on={(v) => set({ a, c, d: v })} />.
      </p>
      <div className="terms" role="img" aria-label={`The sequence: ${s.map(signed).join(", ")}`}>
        {s.map((t, i) => (
          <span key={i} className={i ? "" : "terms__from"}>
            {signed(t)}
            <small>{i}</small>
          </span>
        ))}
      </div>
      {p !== null && (
        <>
          <p className="lab">Measured from {tidy(p)}:</p>
          <div className="terms" role="img" aria-label={`The distances from ${tidy(p)}: ${s.map((t) => tidy(t - p)).join(", ")}`}>
            {s.map((t, i) => (
              <span key={i}>
                {tidy(t - p)}
                <small>{i}</small>
              </span>
            ))}
          </div>
        </>
      )}
      <div className="duo__say" aria-live="polite" style={{ "--say": p === null ? "13em" : "7.5em" } as React.CSSProperties}>
        <p className="big">{p === null ? "Nothing stands still." : c === 1 ? "Everything stands still." : `What stands still is ${tidy(p)}.`}</p>
        <p>
          {p === null
            ? `If p = p + ${d < 0 ? `(${signed(d)})` : d}, there is no p. The steps are all equal, and the sequence is ${signed(a)} ${d < 0 ? "−" : "+"} ${Math.abs(d) === 1 ? "" : `${Math.abs(d)} · `}n.`
            : c === 1
              ? "Without a push and with the factor 1 every sequence is constant."
              : a === p
                ? "Your sequence is this one. Begin somewhere else."
                : `Seen from there the push is gone: each distance is ${signed(c)} times the one before.`}
        </p>
      </div>
    </>
  );
}
