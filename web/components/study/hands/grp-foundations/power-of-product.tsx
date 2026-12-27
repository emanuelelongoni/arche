"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { D4, Q8, S3, commute, power, size, upTo } from "./groups";
import { raised } from "./parts";
import { sup } from "./said";
import "./power-of-product.css";

const GROUPS = [S3, D4, Q8];
const NAMES = ["the permutations of 1, 2, 3", "the symmetries of a square", "the quaternions"];

/** All pairs a, b of a small group: where is (ab)ⁿ = aⁿbⁿ, and where is ab = ba? The reader changes n. */
export default function PowerOfProduct({ n: first = 2, group = 0 }: { n?: number | string; group?: number | string }) {
  const [which, choose] = useState(+group);
  const [n, setN] = useState(+first);
  const [[a, b], put] = useState<[number, number]>([1, 3]);
  const g = GROUPS[which];
  const all = upTo(size(g));
  const holds = (x: number, y: number) => power(g, g.times(x, y), n) === g.times(power(g, x, n), power(g, y, n));
  const pairs = all.flatMap((x) => all.map((y) => [x, y]));
  const [good, free] = [pairs.filter(([x, y]) => holds(x, y)).length, pairs.filter(([x, y]) => commute(g, x, y)).length];
  const [left, right] = [power(g, g.times(a, b), n), g.times(power(g, a, n), power(g, b, n))];
  return (
    <>
      <Choose
        names={NAMES}
        at={which}
        on={(i) => {
          choose(i);
          put(i === 1 ? [1, 4] : [1, i ? 2 : 3]);
        }}
        label="Which group"
      />
      <p>
        Is (<i>ab</i>)<sup><i>n</i></sup> = <i>a</i>
        <sup><i>n</i></sup>
        <i>b</i>
        <sup><i>n</i></sup> for the exponent <i>n</i> = <Scrub value={n} min={-6} max={13} label="The exponent" on={setN} />? Touch a pair.
      </p>
      <div className="duo">
        <div className="powers" style={{ "--n": all.length } as React.CSSProperties}>
          <span className="sym">a \ b</span>
          {all.map((y) => (
            <span key={y}>{g.names[y]}</span>
          ))}
          {all.map((x) => [
            <span key={x}>{g.names[x]}</span>,
            ...all.map((y) => (
              <button
                key={`${x},${y}`}
                type="button"
                aria-label={`a = ${g.names[x]}, b = ${g.names[y]}: ${holds(x, y) ? "the powers agree" : "the powers differ"}`}
                data-free={commute(g, x, y) || undefined}
                data-holds={holds(x, y) || undefined}
                data-now={(x === a && y === b) || undefined}
                onClick={() => put([x, y])}
              />
            )),
          ])}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "16em" } as React.CSSProperties}>
          <p className="lab">
            a = {g.names[a]}, b = {g.names[b]}
          </p>
          <p className="big">{left === right ? `Both sides are ${g.names[left]}.` : raised(`(ab)${sup(n)} is ${g.names[left]}, and a${sup(n)}b${sup(n)} is ${g.names[right]}.`)}</p>
          <p>{commute(g, a, b) ? "The two commute, so it is so for every n." : left === right ? "And yet ab ≠ ba. This exponent does not notice it." : "The two do not commute."}</p>
          <p>
            The equation holds for {good} of the {pairs.length} pairs, and {free} pairs commute.{" "}
            {good === free ? "So with this exponent the equation tells exactly which pairs commute." : good === pairs.length ? "So with this exponent the equation says nothing here." : "So with this exponent it holds for some that do not commute."}
          </p>
        </div>
      </div>
      <p className="lab">
        <span className="powers__key" data-free="" data-holds="" /> commute, and so the equation holds <span className="powers__key" data-holds="" /> do not commute, but it holds <span className="powers__key" /> it does not hold
      </p>
    </>
  );
}
