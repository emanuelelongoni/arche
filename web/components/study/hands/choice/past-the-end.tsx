"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { leap, named, RULES, step, type Place } from "./rows";
import "./choice.css";

const START: Place = { rows: 0, more: 3 };

/** A climb by a rule, with steps and with leaps past infinitely many steps. */
export default function PastTheEnd() {
  const [which, setWhich] = useState(1);
  const [at, go] = useState(START);
  const rule = RULES[which];
  const { rows, more } = at;
  const { x, known } = named(rule, at);
  const inRow = rows < rule.rows;
  const all = rows === Infinity;

  const full = all ? [0, 1, 2] : rows <= 3 ? Array.from({ length: rows }, (_, k) => k) : [0, -1, rows - 1];
  const places = more <= 5 ? Array.from({ length: more }, (_, m) => m) : [0, 1, -1, more - 2, more - 1];
  const chip = (v: bigint, kind?: string) => (
    <b key={`${v}${kind}`} data-kind={kind}>
      {String(v)}
    </b>
  );
  return (
    <>
      <div className="hands__acts">
        <Choose
          label="The rule"
          names={RULES.map((r) => r.name)}
          at={which}
          on={(i) => {
            setWhich(i);
            go(START);
          }}
        />
      </div>
      <p>{rule.says}</p>
      <div className="duo">
        <div className="past" role="group" aria-label="What has been collected so far">
          {full.map((k) =>
            k < 0 ? (
              <div key="gap">⋮</div>
            ) : (
              <div key={k}>
                {[0, 1, 2, 3].map((m) => chip(rule.at(k, m), known && rule.at(k, m) === 0n ? "found" : undefined))}
                <i>…</i>
              </div>
            ),
          )}
          {all && <div>⋮</div>}
          {(inRow || all) && (
            <div>
              {inRow ? places.map((m) => (m < 0 ? <i key="gap">…</i> : chip(rule.at(rows, m)))) : more > 0 && chip(0n, "found")}
              {!known && chip(x, "next")}
            </div>
          )}
        </div>
        <div>
          <div className="duo__say" aria-live="polite" style={{ "--say": "9.5em" } as React.CSSProperties}>
            <p className="big">The rule names {String(x)}.</p>
            <p>
              {known
                ? "It is there already. So the climb is over."
                : more === 0 && rows > 0
                  ? "This is new. It comes directly after no single number, for what stands before it has no last one."
                  : more === 0
                    ? "So far nothing has been collected."
                    : "This is new, so it comes next."}
            </p>
          </div>
          <div className="hands__acts">
            {!known && (
              <button type="button" className="drill__link" onClick={() => go(step(at))}>
                One step
              </button>
            )}
            {inRow && (
              <button type="button" className="drill__link" onClick={() => go(leap(at))}>
                Infinitely many steps
              </button>
            )}
            {inRow && rule.rows === Infinity && rows > 0 && (
              <button type="button" className="drill__link" onClick={() => go({ rows: Infinity, more: 0 })}>
                Infinitely many rows
              </button>
            )}
            {known && (
              <button type="button" className="drill__link" onClick={() => go({ rows: 0, more: 0 })}>
                Begin again
              </button>
            )}
          </div>
        </div>
      </div>
    </>
  );
}
