"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { mul } from "../grp-shared/groups";
import { ORDERS, S3, act, difference } from "./orders-of-three";
import "./orders.css";

/** Two origins in a set of six orders, and the names that they give to a third. */
export default function Orders() {
  const [who, choose] = useState(1);
  const [[x0, x1, y], put] = useState(["ABC", "BAC", "BCA"]);
  const n = S3.names;
  const a = difference(x1, x0);
  const [from0, from1] = [difference(y, x0), difference(y, x1)];
  const wrong = mul(S3, a, from1);
  return (
    <>
      <p>Three things stand in a row, in one of six orders. A permutation moves them: (1 2) exchanges what stands in the first place and in the second. Two people each choose an order and call it e.</p>
      <Choose names={["the green origin", "the brown origin", "the point y"]} at={who} on={choose} label="What the next press sets" />
      <div className="duo">
        <div className="orders">
          {ORDERS.map((w) => (
            <button key={w} type="button" aria-pressed={w === y} data-one={w === x0 || undefined} data-two={w === x1 || undefined} onClick={() => put([who === 0 ? w : x0, who === 1 ? w : x1, who === 2 ? w : y])}>
              <b>{w}</b>
              <span className="one">{n[difference(w, x0)]}</span>
              <span className="two">{n[difference(w, x1)]}</span>
            </button>
          ))}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
          <p className="big">
            The point y = {y} is {n[from0]} in green, and {n[from1]} in brown.
          </p>
          <p>
            {x0 === x1 ? "The two people chose the same origin. So they agree about everything." : `The brown origin is ${x1} = a · ${x0}, with a = ${n[a]}. And green is always brown times a:`}
          </p>
          <p>{x0 !== x1 && `${n[from0]} = ${n[from1]} · ${n[a]}.`}</p>
          <p>{x0 === x1 ? "" : wrong === from0 ? "For this y the factor a could also stand on the left. Try the others." : `With a on the left it would be ${n[wrong]}, which is ${act(wrong, x0)} in green, and not y.`}</p>
        </div>
      </div>
    </>
  );
}
