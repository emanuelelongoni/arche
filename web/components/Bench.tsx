"use client";

import { useState, useSyncExternalStore } from "react";
import { firstLost, rests, uses, type BenchView } from "../lib/bench";
import { Html } from "./Html";
import { onOwn, ownInProof, ownNow } from "./study/hands/ana-contract/own";

const COUNT = ["no condition", "one condition", "two of the conditions", "three of the conditions", "four of the conditions", "five of the conditions", "six of the conditions"];

/**
 * A proof in one place, with the conditions of its theorem. The reader takes one away and says which line is the first
 * that no longer follows. With `carry` the lines can also say what they mean for the step that the reader drew.
 */
export function Bench({ bench: b, carry }: { bench: BenchView; carry: boolean }) {
  const [out, setOut] = useState<string | null>(null);
  const [touched, touch] = useState<number | null>(null);
  const [wrong, setWrong] = useState<number | null>(null);
  const [shown, show] = useState(false);
  const [carried, setCarried] = useState(false);
  const own = useSyncExternalStore(onOwn, ownNow, ownNow);
  const mine = carry && carried ? ownInProof(own) : null;
  const w = out === null ? undefined : b.without[out];

  const take = (id: string | null) => {
    setOut(id);
    touch(null);
    setWrong(null);
    show(false);
  };
  const reveal = () => {
    show(true);
    setWrong(null);
  };
  const press = (n: number) => {
    if (!w || shown) return touch(touched === n ? null : n);
    if (n === firstLost(b, w)) reveal();
    else setWrong(n);
  };
  const near = touched ? uses(b, touched) : [];
  const all = touched ? rests(b, touched) : new Set<string | number>();
  const lit = (x: string | number) => (near.includes(x) ? "near" : all.has(x) ? "far" : undefined);
  const conditions = [...all].filter((x) => typeof x === "string").length;

  return (
    <section className="plate bench light-day" data-study="" aria-label="The proof on the bench">
      <p className="lab">The conditions</p>
      <div className="conds">
        {b.conditions.map((c) => (
          <button key={c.id} type="button" className="cond" aria-pressed={out === c.id} data-lit={lit(c.id)} onClick={() => take(out === c.id ? null : c.id)}>
            <span className="cond__was" dangerouslySetInnerHTML={{ __html: c.says }} />
            {out === c.id && <span className="cond__now" dangerouslySetInnerHTML={{ __html: b.without[c.id].instead }} />}
          </button>
        ))}
      </div>
      <div className="bench__mid">
        <ol className="lines">
          {b.lines.map((l, i) => {
            const n = i + 1;
            const state = w && shown ? (n === firstLost(b, w) ? "first" : w.stands.includes(n) ? "stands" : "falls") : wrong === n ? "wrong" : undefined;
            return (
              <li key={n} data-state={state} data-lit={touched === n ? "self" : lit(n)}>
                <button type="button" onClick={() => press(n)}>
                  <b>{n}</b>
                  <span dangerouslySetInnerHTML={{ __html: l.says }} />
                </button>
                {mine?.[i] && state !== "falls" && state !== "first" && <p className="bench__own">{mine[i]}</p>}
              </li>
            );
          })}
        </ol>
        <div className="bench__side">
          <div className="bench__say" aria-live="polite">
            {touched ? (
              <p>
                Line {touched} {near.length ? "uses what is marked." : "uses none of the conditions and no other line."} {near.some((x) => typeof x === "number") && "The paler marks are what those lines use in turn."} {near.length > 0 && `In all it rests on ${conditions === b.conditions.length ? "all the conditions" : COUNT[conditions]}.`}
              </p>
            ) : !w ? (
              <p>Press a condition to take it away, or a line to see what it rests on.</p>
            ) : shown ? (
              <>
                <Html html={w.why} />
                {w.still && <Html html={w.still} />}
                <Html className="bench__ex" html={w.example} />
              </>
            ) : wrong ? (
              <p>
                {!w.stands.includes(wrong)
                  ? `Line ${wrong} is lost, but an earlier line is lost before it.`
                  : rests(b, wrong).has(out!)
                    ? `Line ${wrong} still stands, though for another reason.`
                    : `Line ${wrong} still stands. It does not need this condition, and nothing it rests on does.`}
              </p>
            ) : (
              <p>
                <b>
                  Now <span dangerouslySetInnerHTML={{ __html: w.instead }} />.
                </b>{" "}
                Which is the first line that no longer follows? Press it.
              </p>
            )}
          </div>
          {w && !shown && (
            <button type="button" className="drill__link" onClick={reveal}>
              Show me
            </button>
          )}
          {shown && (
            <button type="button" className="drill__link" onClick={() => take(null)}>
              Put it back
            </button>
          )}
          {carry && (
            <button type="button" className="drill__link" aria-pressed={carried} onClick={() => setCarried(!carried)}>
              {carried ? "Without my step" : "Carry my own step through"}
            </button>
          )}
        </div>
      </div>
    </section>
  );
}
