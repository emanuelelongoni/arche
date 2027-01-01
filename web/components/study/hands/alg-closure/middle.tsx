"use client";

import { useState } from "react";
import { Press, listed } from "../alg-shared/press";
import "../alg-shared/small.css";

const L = ["1", "2", "3", "4", "5"];
const R = ["p", "q", "r", "s"];
const from = (i: number) => [60, 34 + i * 52] as const;
const to = (j: number) => [300, 52 + j * 57] as const;

/** A map from five points to four, both to be changed: the image of A, and the largest C whose inverse image lies in A. */
export default function Middle() {
  const [h, turn] = useState([0, 0, 1, 2, 2]);
  const [A, put] = useState([true, true, true, false, true]);
  const image = R.map((_, j) => h.some((y, i) => y === j && A[i]));
  const all = R.map((_, j) => h.every((y, i) => y !== j || A[i]));
  const set = (o: boolean[], names: string[]) => `{${names.filter((_, i) => o[i]).join(", ")}}`;
  const [only, bare] = [R.filter((_, j) => image[j] && !all[j]), R.filter((_, j) => !h.includes(j))];
  return (
    <>
      <p>Press the points on the left that shall belong to A. Press an arrow at its middle, and it leads to the next point.</p>
      <div className="duo duo--even">
        <svg viewBox="0 0 360 280" className="art art--square" role="group" aria-label="A map h from five points to four" style={{ maxWidth: 440, margin: "0 auto" }}>
          {h.map((j, i) => {
            const [[x, y], [u, v]] = [from(i), to(j)];
            const [m, n] = [x + (u - x) * 0.36, y + (v - y) * 0.36];
            return (
              <g key={i}>
                <path className={A[i] ? "hop hop-a" : "axis"} d={`M${x + 18} ${y}L${u - 20} ${v}`} />
                <Press x={+m.toFixed(1)} y={+n.toFixed(1)} label={`${L[i]} goes to ${R[j]}. Let it go to the next`} on={() => turn(h.map((o, k) => (k === i ? (o + 1) % 4 : o)))}>
                  <circle r={7} fill="var(--field)" stroke="var(--canopy)" strokeWidth={1.6} />
                </Press>
              </g>
            );
          })}
          {L.map((l, i) => (
            <Press key={l} x={from(i)[0]} y={from(i)[1]} pressed={A[i]} label={`${l} belongs to A`} on={() => put(A.map((o, k) => (k === i ? !o : o)))}>
              <circle r={16} fill={A[i] ? "var(--canopy)" : "var(--air-2)"} stroke="var(--canopy)" />
              <text style={{ fill: A[i] ? "#fff" : "var(--ink)" }}>{l}</text>
            </Press>
          ))}
          {R.map((r, j) => (
            <g key={r} transform={`translate(${to(j).join(" ")})`}>
              {all[j] && <circle r={21} fill="none" stroke="var(--other)" strokeWidth={2.6} />}
              <circle r={15} fill={image[j] ? "var(--canopy)" : "var(--air-2)"} stroke="var(--canopy)" />
              <text dominantBaseline="central" style={{ fontStyle: "italic", fill: image[j] ? "#fff" : "var(--ink)" }}>
                {r}
              </text>
            </g>
          ))}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13.5em" } as React.CSSProperties}>
          <p>
            <span className="lab">filled: reached from A, the image</span>
            <br />
            <span className="keep">h(A) = {set(image, R)}</span>
          </p>
          <p>
            <span className="lab">with a ring: all that comes here comes from A</span>
            <br />
            <span className="keep">C = {set(all, R)}</span>
          </p>
          <p>
            {only.length ? `${listed(only)} ${only.length > 1 ? "are" : "is"} reached from A, but also from outside. ` : ""}
            {bare.length ? `Nothing leads to ${bare.length > 1 ? listed(bare).replace(" and ", " or ") : bare[0]}, so ${bare.length > 1 ? "they have rings" : "it has a ring"} whatever A is.` : ""}
            {!only.length && !bare.length ? "Here the two are the same: every point is reached, and none both from A and from outside." : ""}
          </p>
        </div>
      </div>
    </>
  );
}
