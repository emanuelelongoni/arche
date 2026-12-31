"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { factors, firstGap, spoil } from "./squares";
import "./squares.css";

const PRIMES = [3, 7, 11, 19, 23];
const COUNTS = [1, 2, 3, 4, 5];

/** Neighbours that are spoiled, each by a prime of its own. The order of the primes can be changed. */
export default function Gaps() {
  const [order, setOrder] = useState([3, 7]);
  /** The smallest n found so far, for each number of neighbours. */
  const [best, setBest] = useState<Record<number, number>>({ 2: spoil([3, 7]) });
  const put = (o: number[]) => {
    setBest({ ...best, [o.length]: Math.min(best[o.length] ?? Infinity, spoil(o)) });
    setOrder(o);
  };
  const n = spoil(order);
  const k = order.length;
  const swap = (i: number) => put(order.map((q, j) => (j === i ? order[i + 1] : j === i + 1 ? order[i] : q)));
  return (
    <>
      <p>How many neighbours shall be spoiled?</p>
      <Choose names={COUNTS.map(String)} at={k - 1} on={(i) => put(PRIMES.slice(0, i + 1))} label="How many neighbours" />
      <p aria-live="polite">
        Each neighbour gets a prime q of its own and the remainder q modulo q². The smallest number for this order of the primes is <b>n = {n}</b>.
      </p>
      <ol className="sq__gap">
        {order.map((q, i) => (
          <li key={q}>
            <span>
              n + {i + 1} = {n + i + 1} ={" "}
              {factors(n + i + 1).map(([p, a], j) => (
                <span key={p}>
                  {j > 0 && " · "}
                  {p === q ? <b>{p}</b> : p}
                  {a > 1 && <sup>{a}</sup>}
                </span>
              ))}
            </span>
            {i < k - 1 && (
              <button type="button" onClick={() => swap(i)} aria-label={`Exchange the primes ${q} and ${order[i + 1]}`}>
                exchange {q} and {order[i + 1]}
              </button>
            )}
          </li>
        ))}
      </ol>
      <p>
        {k > 1 && `The smallest n that you have found with these primes is ${best[k]}. `}
        If one does not prescribe any primes, the first {k === 1 ? "number that is not a sum of two squares is " : `${k} neighbours that are not sums of two squares are ${firstGap(k) + 1} to `}
        {firstGap(k) + k}.
      </p>
    </>
  );
}
