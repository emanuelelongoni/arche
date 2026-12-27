"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { list } from "../grp-permutations/draw";
import { upTo } from "../grp-permutations/perm";
import { type Graph, circle, colours, degrees, greedy, line, ring } from "./graph";
import { Net } from "./net";

const eleven = (): Graph => ({ n: 11, l: [...upTo(5).flatMap((i) => [line(i, (i + 1) % 5), line(i, 5 + ((i + 1) % 5)), line(5 + i, (i + 1) % 5)]), ...upTo(5).map((i) => [5 + i, 10])] });
const GIVEN: { name: string; g: Graph; at: number[][]; order: number[] }[] = [
  { name: "a path", g: { n: 4, l: [[0, 1], [1, 2], [2, 3]] }, at: upTo(4).map((i) => [60 + 93 * i, 150]), order: [0, 3, 1, 2] },
  { name: "two rows", g: { n: 8, l: upTo(4).flatMap((i) => upTo(4).filter((j) => j !== i).map((j) => [i, 4 + j])) }, at: upTo(8).map((i) => [60 + 93 * (i % 4), i < 4 ? 70 : 230]), order: [0, 4] },
  { name: "a ring", g: ring(7), at: circle(7, 200, 155, 118), order: [0, 1] },
  { name: "eleven points", g: eleven(), at: [...circle(5, 200, 158, 128), ...circle(5, 200, 158, 66), [200, 158]], order: [0, 1, 2] },
];

/** The reader chooses the order; each point gets the least colour that is free. */
export default function Greedy() {
  const [i, choose] = useState(0);
  const [order, set] = useState(GIVEN[0].order);
  const { g, at } = GIVEN[i];
  const c = greedy(g, order);
  const [used, least, most] = [Math.max(...c), colours(g), Math.max(...degrees(g)) + 1];
  const all = order.length === g.n;
  const last = order.at(-1);
  return (
    <>
      <p>Press the points in any order. Each gets the least colour that none of its neighbours has so far.</p>
      <Choose names={GIVEN.map((x) => x.name)} at={i} on={(j) => { choose(j); set(GIVEN[j].order); }} label="Which graph" />
      <div className="duo">
        <Net g={g} at={at} W={400} H={300} press={(x) => !order.includes(x) && set([...order, x])} names={(x) => c[x] || ""} look={(x) => (c[x] ? `net__c${c[x]}` : "spot--stays")} label={`Colours so far: ${c.map((k) => k || "none").join(", ")}`} />
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">{all ? (used > least ? `${used} colours, and ${least} would do.` : `${used} colours, and fewer are not enough.`) : order.length ? `${order.length} of ${g.n} points have a colour.` : "No point has a colour yet."}</p>
          <p>
            {all
              ? used > least
                ? "Your order has wasted a colour. Is there a better one?"
                : i === 3 ? "And no three of these points are neighbours of each other." : "Can you find an order that needs more?"
              : last !== undefined && `The last one has got the colour ${c[last]}${c[last] > 1 ? `, since its neighbours have ${list(upTo(c[last] - 1).map((k) => k + 1))}` : ", which was free"}.`}
          </p>
          <p>No point has more than {most - 1} neighbours, so {most} colours are enough in every order.</p>
          <p className="hands__acts">
            {!all && <button type="button" className="btn" onClick={() => set([...order, ...upTo(g.n).filter((x) => !order.includes(x))])}>Colour the others in turn</button>}
            {order.length > 0 && <button type="button" className="btn" onClick={() => set([])}>Take all colours away</button>}
          </p>
        </div>
      </div>
    </>
  );
}
