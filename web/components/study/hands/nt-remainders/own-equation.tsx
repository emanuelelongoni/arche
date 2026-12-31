"use client";

import { useState, type CSSProperties } from "react";
import { Scrub, signed } from "../kit";
import { forbids, sides, span, whole } from "./classes";
import { Clock, Pow, list } from "./parts";

const TOP = 60;

/** An equation y^a = x^b + c of the reader's own, and a modulus: do the values of the two sides meet? */
export default function OwnEquation() {
  const [e, put] = useState({ a: 5, b: 2, c: 4 });
  const [m, setM] = useState(10);
  const [all, show] = useState(false);
  const { left, right } = sides(e, m);
  const meet = span(m).filter((k) => left.has(k) && right.has(k));
  const found = whole(e);
  const good = span(TOP - 1, 2).filter((v) => forbids(e, v));
  const change = (d: Partial<typeof e>) => {
    put({ ...e, ...d });
    show(false);
  };
  const exponent = (k: "a" | "b") => <Scrub value={e[k]} min={1} max={12} label={`The exponent of ${k === "a" ? "y" : "x"}`} on={(v) => change({ [k]: v })} />;
  return (
    <div className="duo">
      <Clock m={m} on={(h) => right.has(h)} ring={(h) => left.has(h)} label={`A clock with ${m} hours. The two sides of the equation have ${meet.length} values in common.`} />
      <div>
        <p className="rm-eq">
          <span>
            <i>y</i>
            <sup>{exponent("a")}</sup> ={" "}
          </span>
          <span>
            <i>x</i>
            <sup>{exponent("b")}</sup> +{" "}
          </span>
          <Scrub value={e.c} min={-40} max={40} label="The number that is added" show={(v) => (v < 0 ? `(${signed(v)})` : `${v}`)} on={(c) => change({ c })} />
          <br />
          <span>
            modulo <Scrub value={m} min={2} max={TOP} label="The modulus" on={setM} />
          </span>
        </p>
        <div className="duo__say rm-small" aria-live="polite" style={{ "--say": "15em" } as CSSProperties}>
          <p>
            <span className="rm-key rm-key--ring" />
            <Pow x="y" n={e.a} /> has {left.size} of {m} values. <span className="rm-key" />
            The right side has {right.size}.
          </p>
          <p className="big">
            {meet.length
              ? `They meet, for example at ${meet[0]}, for x = ${right.get(meet[0])} and y = ${left.get(meet[0])}. So ${m} does not forbid the equation.`
              : `They do not meet. So the equation has no solution in integers.`}
          </p>
          {found ? (
            <p>
              No modulus can forbid this equation. It has the solution x = {signed(found[0])}, y = {signed(found[1])} in integers.
            </p>
          ) : all ? (
            <p>{good.length ? `Up to ${TOP} it is forbidden by ${list(good)}.` : `No modulus up to ${TOP} forbids it. A short search found no solution in integers. These tests alone do not decide whether there is one.`}</p>
          ) : (
            <p className="hands__acts">
              <button type="button" className="drill__link" onClick={() => show(true)}>
                Show all moduli up to {TOP} that forbid it
              </button>
            </p>
          )}
        </div>
      </div>
    </div>
  );
}
