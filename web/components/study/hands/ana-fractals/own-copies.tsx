"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { dec } from "../numbers";
import { exponent, pieces, starts } from "./copies";
import "./own-copies.css";

const GIVEN = [
  { name: "½ and ¼", r: [50, 25] },
  { name: "0.40 and 0.10", r: [40, 10] },
  { name: "three copies", r: [20, 20, 20] },
  { name: "copies that overlap", r: [60, 55] },
];
const [W, STEP] = [680, 30];
const list = (t: string[]) => `${t.slice(0, -1).join(", ")} and ${t.at(-1)}`;

/** The reader chooses the ratios of the copies, and the page solves the equation for s and says whether it means anything. */
export default function OwnCopies() {
  const [per, setPer] = useState([40, 10]);
  const r = per.map((p) => p / 100);
  const sum = per.reduce((a, x) => a + x, 0);
  const s = exponent(r);
  const at = starts(r);
  const max = per.length === 2 ? 60 : 45;
  return (
    <>
      <p>
        A set in a stick of length 1 consists of copies of itself, from left to right, with the ratios{" "}
        {per.map((p, i) => (
          <span key={i}>
            {i > 0 && (i === per.length - 1 ? " and " : ", ")}
            <Scrub value={p} min={5} max={max} px={7} label={`The ratio of copy ${i + 1}, in hundredths`} show={(v) => dec(v / 100)} on={(v) => setPer(per.map((x, k) => (k === i ? v : x)))} />
          </span>
        ))}
        .
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.r.join() === per.join())} on={(i) => setPer(GIVEN[i].r)} label="Ratios to begin with" />
      <svg viewBox={`0 0 720 ${6 * STEP}`} className="art" role="img" aria-label="The first five steps">
        <rect className="whole" x={20} y={0} width={W} height={16} />
        {[0, 1, 2, 3, 4].map((n) =>
          r.map((x, i) =>
            pieces(r, n).map(([a, l], k) => <rect key={`${n} ${i} ${k}`} className={`copy-${i}`} data-over={sum > 100 || undefined} x={(20 + (at[i] + x * a) * W).toFixed(1)} y={(n + 1) * STEP} width={Math.max(0.8, x * l * W).toFixed(1)} height={16} />),
          ),
        )}
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7em", "--say-narrow": "11.5em" } as React.CSSProperties}>
        <p className="big">
          {sum > 100 ? (
            <>The equation gives s ≈ {dec(s)}. This is not the dimension.</>
          ) : (
            <>
              The dimension is s {sum === 100 ? "=" : "≈"} {dec(s, sum === 100 ? 0 : 3)}.
            </>
          )}
        </p>
        <p>
          {sum > 100
            ? "The copies lie partly on top of each other, and the equation counts the common part twice. The set is the whole stick, for the copies leave no gap. Its dimension is 1."
            : sum === 100
              ? "The copies fill the stick without a gap and without lying on top of each other. The set is the whole stick, and the equation gives its dimension."
              : new Set(per).size === 1
                ? `Equal copies get equal parts of the mass, ${per.length === 2 ? "a half" : "a third"} each. The number s is the only one for which these parts add up to the whole.`
                : `Rounded to hundredths, the copies get ${list(r.map((x) => dec(x ** s)))} of the mass. The smaller a copy is, the less it gets, but always more than its ratio says. The number s is the only one for which the exact parts add up to the whole.`}
        </p>
      </div>
    </>
  );
}
