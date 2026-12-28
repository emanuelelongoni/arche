"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { upTo } from "../grp-foundations/groups";
import { count } from "../grp-foundations/said";
import { covers, hull, type Point } from "./sets";
import "./nails.css";

const [COLS, ROWS, GAP] = [9, 6, 56];
const START = { a: ["1,1", "3,4"], b: ["6,1", "7,4"] };
const read = (s: string) => s.split(",").map(Number) as Point;

/** Two sets of nails, a rubber band around each, and one around both. */
export default function Nails() {
  const [kind, choose] = useState(0);
  const [{ a, b }, put] = useState(START);
  const [A, B, AB] = [a, b, [...a, ...b]].map((s) => hull(s.map(read)));
  const path = (c: Point[]) => (c.length ? `M${c.map(([x, y]) => `${(x + 0.5) * GAP} ${(ROWS - y - 0.5) * GAP}`).join("L")}${c.length > 2 ? "Z" : ""}` : "");
  const where = (x: number, y: number) => (covers(A, [x, y]) ? "a" : covers(B, [x, y]) ? "b" : covers(AB, [x, y]) ? "new" : undefined);
  const fresh = upTo(COLS).flatMap((x) => upTo(ROWS).filter((y) => where(x, y) === "new")).length;
  const touch = (at: string) => {
    const [mine, other] = kind ? [b, a] : [a, b];
    const next = mine.includes(at) ? mine.filter((p) => p !== at) : [...mine, at];
    const rest = other.filter((p) => p !== at);
    put(kind ? { a: rest, b: next } : { a: next, b: rest });
  };
  const inOne = AB.every((p) => covers(A, p)) || AB.every((p) => covers(B, p));
  return (
    <>
      <Choose names={["nails of A", "nails of B"]} at={kind} on={choose} label="Which nails to put in" />
      <p>Touch the board to drive in a nail, or to pull it out.</p>
      <div className="duo">
        <svg viewBox={`0 0 ${COLS * GAP} ${ROWS * GAP}`} className="art nails" role="group" aria-label="A board">
          <path className="nails__both" d={path(AB)} />
          <path className="nails__a" d={path(A)} />
          <path className="nails__b" d={path(B)} />
          {upTo(ROWS).flatMap((r) =>
            upTo(COLS).map((x) => {
              const y = ROWS - 1 - r;
              const at = `${x},${y}`;
              const nail = a.includes(at) ? "nail of A" : b.includes(at) ? "nail of B" : "";
              return (
                <g
                  key={at}
                  className="nails__peg"
                  data-in={where(x, y)}
                  transform={`translate(${(x + 0.5) * GAP} ${(r + 0.5) * GAP})`}
                  role="button"
                  tabIndex={0}
                  aria-label={`Column ${x + 1}, row ${y + 1}${nail && `, ${nail}`}`}
                  aria-pressed={!!nail}
                  onClick={() => touch(at)}
                  onKeyDown={(e) => {
                    if (e.key !== "Enter" && e.key !== " ") return;
                    e.preventDefault();
                    touch(at);
                  }}
                >
                  <circle r={24} className="hit" />
                  <circle r={nail ? 10 : 4.5} className="nails__o" />
                </g>
              );
            }),
          )}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as React.CSSProperties}>
          <p className="big">{!a.length || !b.length ? "One of the two sets is empty." : inOne ? "One band already holds everything." : "Together they reach further."}</p>
          <p>
            {!a.length || !b.length
              ? "Then c(A ∪ B) is just the closure of the other one."
              : inOne
                ? "The closure of one set contains the other set. So c(A ∪ B) is the same as c(A) ∪ c(B)."
                : `The dashed band goes round all nails. ${fresh ? `${count(fresh, "point")} of the board (orange) ${fresh === 1 ? "lies" : "lie"} in c(A ∪ B), but neither in c(A) nor in c(B).` : "No point of this board is new, but between the points of the board there may be some."}`}
          </p>
        </div>
      </div>
    </>
  );
}
