"use client";

import { useState, type CSSProperties } from "react";
import { Choose, Scrub } from "../kit";
import { floors, span } from "./ideals";
import "./noether.css";

const START: Record<string, number[][]> = {
  "2 and X²": [[2, 0, 0, 0], [0, 0, 1, 0]],
  "6 and 2X + 4": [[6, 0, 0, 0], [4, 2, 0, 0]],
  "2X + 1 and 3X²": [[1, 2, 0, 0], [0, 0, 3, 0]],
};
const POWERS = ["", "X", "X²", "X³"];
const ORDER = [3, 2, 1, 0];

/** An integer polynomial in words, highest power first. */
const show = (f: readonly bigint[]) =>
  span(f.length)
    .reverse()
    .filter((k) => f[k] !== BigInt(0))
    .map((k, i) => {
      const [v, low] = [f[k], f[k] < BigInt(0)];
      const a = low ? -v : v;
      return `${i ? (low ? " − " : " + ") : low ? "−" : ""}${a === BigInt(1) && k ? "" : a}${POWERS[k]}`;
    })
    .join("");

/** Up to three integer polynomials, and the leading coefficients of their ideal, degree by degree. */
export default function Floors() {
  const [polys, set] = useState(START["2 and X²"]);
  const rows = floors(polys, 4);
  const names = Object.keys(START);
  const lead = rows.map((r, k) => (r ? r[k] : BigInt(0)));
  const fresh = lead.map((v, k) => v !== BigInt(0) && v !== lead[k - 1]);
  const list = rows.filter((_, k) => fresh[k]).map((r) => show(r!));
  return (
    <>
      <Choose names={names} at={names.findIndex((n) => JSON.stringify(START[n]) === JSON.stringify(polys))} on={(i) => set(START[names[i]])} label="Examples" />
      {polys.map((p, i) => (
        <p key={i} className="rn-eq">
          {ORDER.map((k) => (
            <span key={k}>
              <Scrub value={p[k]} min={-9} max={9} label={`Polynomial ${i + 1}, ${k ? `coefficient of ${POWERS[k]}` : "constant term"}`} show={(v) => (v < 0 ? `(−${-v})` : v)} on={(v) => set(polys.map((q, j) => (j === i ? q.map((w, l) => (l === k ? v : w)) : q)))} />
              <i>{POWERS[k]}</i>
              {k > 0 && " + "}
            </span>
          ))}
        </p>
      ))}
      <div className="rn-floors">
        {ORDER.map((k) => (
          <p key={k} data-new={fresh[k] || undefined}>
            <span>degree {k}</span>
            <span>{rows[k] ? `multiples of ${lead[k]}, as in ${show(rows[k]!)}` : "only 0"}</span>
          </p>
        ))}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6em" } as CSSProperties}>
        <p>On each floor stand the leading coefficients of the polynomials of this degree in the ideal, and 0. Above degree 3 the floors are the same as in degree 3.</p>
        <p className="big">{list.length ? `A list from below: ${list.join(", ")}.` : "The ideal is 0."}</p>
      </div>
    </>
  );
}
