"use client";

import { useState } from "react";
import { Layers } from "../set-maps/layers";
import { send, then, told, undo, type Match } from "./moves";

const [CUPS, SAUCERS] = [["1", "2", "3"], ["p", "q", "r"]];

/** Two ways to put three cups on three saucers, and the one step from the first to the second, on either side. */
export default function Cups() {
  const [{ j, k, order }, set] = useState<{ j: Match; k: Match; order: Match }>({ j: [0, 1, 2], k: [1, 0, 2], order: [0, 1, 2] });
  const [a, b] = [then(undo(j), k), then(k, undo(j))];
  const plain = [j, k].map((m) => m.every((v, i) => order[v] === i));
  // The saucer s stands at the place order[s] of the drawing.
  const names = order.map((_, place) => SAUCERS[order.indexOf(place)]);
  const drawn = (m: Match) => m.map((v) => order[v]);
  const put = (mine: boolean) => (i: number, place: number) => set({ order, j: mine ? send(j, i, order.indexOf(place)) : j, k: mine ? k : send(k, i, order.indexOf(place)) });
  const picture = (m: Match, name: string, mine: boolean) => (
    <div>
      <p className="lab">{name}</p>
      <Layers
        label={`${name}: cups above, saucers below`}
        pitch={150}
        send={put(mine)}
        rows={[
          { names: CUPS, tone: () => (mine ? "a" : "b"), says: (i) => `Cup ${CUPS[i]}, on saucer ${SAUCERS[m[i]]}` },
          { names, tone: () => "off" },
        ]}
        steps={[{ f: drawn(m), on: () => mine }]}
      />
    </div>
  );
  return (
    <>
      <p>Pull a cup to another saucer. The cup that stood there takes its place.</p>
      <div className="duo duo--even">
        {picture(j, "mine, j", true)}
        {picture(k, "yours, k", false)}
      </div>
      <div aria-live="polite" style={{ minHeight: "11em" }}>
        <p>
          <b>From mine to yours on the saucers</b>, after serving as I did: {told(b, SAUCERS)}. This is b, with b ∘ j = k.
        </p>
        <p>
          <b>From mine to yours on the shelf</b>, before serving as I did: {told(a, CUPS)}. This is a, with j ∘ a = k.
        </p>
        <p>
          {plain[0]
            ? "Mine looks as if it did nothing. Put the saucers in another order, and see."
            : plain[1]
              ? "In this drawing it is yours that looks as if it did nothing."
              : "In this drawing neither looks as if it did nothing. No cup has moved for that, only saucers in a picture."}
        </p>
      </div>
      <p className="hands__acts">
        <button type="button" className="btn btn--primary" onClick={() => set({ j, k, order: order.map((v) => (v + 1) % 3) })}>
          Draw the saucers in another order
        </button>
      </p>
    </>
  );
}
