"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { dec } from "../numbers";
import { last } from "../prob-evidence/table";
import { Say, about, round } from "../prob-shared/parts";
import { after, before, listed, mean, type Shape } from "./prior";

const SHAPES: Shape[] = ["even", "falling"];
const X = (N: number) => 22 + (N - 4) * 5.75;

/** The reader's own printer: which sizes, with which weights, and which largest ticket was drawn. */
export default function OwnPrior() {
  const [shape, form] = useState<Shape>("even");
  const [[from, to], sizes] = useState([20, 80]);
  const [m, draw] = useState(30);
  const old = before(shape, from, to);
  const now = after(old, m);
  const high = Math.max(...old.map((x) => x.w), ...(now ?? []).map((x) => x.w));
  const Y = (w: number) => 250 - (w / high) * 215;
  const gone = old.filter((x) => x.N < m).reduce((s, x) => s + x.w, 0);
  const possible = to - Math.max(from, m) + 1;
  return (
    <>
      <p>
        Your printer makes boxes with <Scrub value={from} min={4} max={to} px={8} label="Smallest box" on={(v) => sizes([v, to])} /> to <Scrub value={to} min={from} max={100} px={8} label="Largest box" on={(v) => sizes([from, v])} /> tickets. Four were drawn, and the largest is <Scrub value={m} min={4} max={100} px={8} label="Largest ticket" on={draw} />.
      </p>
      <Choose names={["all sizes equally often", "small ones more often, like 1/N"]} at={SHAPES.indexOf(shape)} on={(i) => form(SHAPES[i])} label="How often each size is made" />
      <div className="duo">
        <svg viewBox="0 0 600 300" className="art" role="img" aria-label="Weights of the sizes, before the draw as a line and after it as bars">
          <path className="axis" d="M16 250H584" />
          {now?.map((x) => x.w > 0 && <rect key={x.N} className={x.N <= last(m) ? "pb-bar pb-bar--on" : "pb-bar"} x={round(X(x.N) - 2.2)} width={4.4} y={round(Y(x.w))} height={round(250 - Y(x.w))} />)}
          <path className="pb-line pb-line--other" d={`M${round(X(from) - 2.8)} 250V${round(Y(old[0].w))}${old.map((x) => `L${round(X(x.N))} ${round(Y(x.w))}`).join("")}H${round(X(to) + 2.8)}V250`} />
          {[20, 40, 60, 80, 100].map((N) => (
            <text key={N} x={Math.min(X(N), 575)} y={288}>
              {N}
            </text>
          ))}
        </svg>
        <Say tall={10.7} narrow={15.4}>
          {now ? (
            <>
              <p className="big">
                {possible === 1 ? `The box holds ${to} tickets.` : `On average ${about(mean(old), 1)} before, and ${about(mean(now), 1)} after.`}
              </p>
              <p>
                {possible === 1
                  ? "It is the only size that this printer makes and that can hold your ticket."
                  : last(m) >= to
                    ? `All sizes from ${Math.max(from, m)} to ${to} are still possible, and they all lie in the confidence list from ${m} to ${last(m)}. So the chance that N is in the list is 1.`
                    : from > last(m) ? `The confidence list from ${m} to ${last(m)} contains no size of this printer. So the chance that N is in the list is 0.` : `The size lies in the confidence list from ${m} to ${last(m)} with the chance ${listed(now, m) > 0.9995 ? "above 0.999" : about(listed(now, m), 3)}.`}{" "}
                {gone > 0 && possible > 1 ? `The draw has excluded sizes that had the weight ${about(gone)} together.` : ""}
              </p>
            </>
          ) : (
            <>
              <p className="big">This cannot happen.</p>
              <p>
                Your printer makes no box that holds the ticket {m}. All products are 0, and one cannot divide by their sum. If you hold this ticket, then what you believed about the printer is wrong.
              </p>
            </>
          )}
        </Say>
      </div>
    </>
  );
}
