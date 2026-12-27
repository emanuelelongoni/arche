"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { upTo } from "../set-numbers/counting";
import { BUILD, WAYS, sizes, stays } from "./along";
import "./come-along.css";

/** A way C → G → C on which nothing happens, and what becomes of it under a construction of the reader's choice. */
export default function ComeAlong() {
  const [{ way, build }, set] = useState({ way: 0, build: 1 });
  const [a, b, c] = sizes(way, build);
  const { of, comes } = BUILD[build];
  const { what } = WAYS[way];
  const small = b < a;
  return (
    <>
      <p>From C to another group and back to C, so that nothing has happened in the end:</p>
      <Choose names={WAYS.map((w) => w.name)} at={way} on={(i) => set({ way: i, build })} label="The way" />
      <p>What do you take along?</p>
      <Choose names={BUILD.map((o) => o.name)} at={build} on={(i) => set({ way, build: i })} label="A construction" />
      <div className="along" role="img" aria-label={`${a} ${of} of C, ${b} of ${what}, ${c} of C`}>
        {[a, b, c].map((n, i) => (
          <div key={i} data-small={(i === 1 && small) || undefined}>
            <span>
              {upTo(n).map((k) => (
                <i key={k} />
              ))}
            </span>
            <b>{i === 1 ? what : "C"}</b>
          </div>
        ))}
      </div>
      <div className="duo__say" style={{ "--say": "9.5em" } as React.CSSProperties} aria-live="polite">
        <p className="big">{comes ? "It comes along." : small ? "It cannot come along." : "This way does not forbid it."}</p>
        <p>
          {comes
            ? `This is a functor, so ${a} things go to ${b} and come back, each to its own place. There must be room for them in the middle, on every way like this, and there is.`
            : small
              ? `${a} things would have to go through ${b} and come back, each to its own place. Whatever maps one chooses, they cannot. One such way is enough: the centre is no functor.`
              : stays(way)
                ? "Here the other element of C goes to an element of the centre, so even the first idea works, to let each homomorphism work on the centre only. A way on which all goes well proves nothing about the others."
                : "There is room for two in the middle. Still the first idea fails here, to let each homomorphism work on the centre only: the other element of C goes to a reflection, which does not commute with everything. To exclude every other choice too, one needs a better way."}
        </p>
      </div>
    </>
  );
}
