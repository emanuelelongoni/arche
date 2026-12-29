"use client";

import { useState, type CSSProperties } from "react";
import { Scrub } from "../kit";
import { left, pairs, same } from "./last-boxes";
import type { Shape } from "./types";
import "./grp-abelian.css";

const PLACES = ["first", "second", "third", "fourth"];
const [W, TOP] = [46, 20];

const Power = ({ of: k }: { of: number }) =>
  k === 0 ? (
    <>1</>
  ) : (
    <>
      <i>p</i>
      {k > 1 && <sup>{k}</sup>}
    </>
  );
/** A sum of powers of p, equal ones taken together. */
function Sum({ of }: { of: number[] }) {
  const terms = [...new Set(of)].map((k) => [k, of.filter((x) => x === k).length]);
  return (
    <>
      {terms.map(([k, n], i) => (
        <span key={k}>
          {i > 0 && " + "}
          {n > 1 && k > 0 ? n : ""}
          {k === 0 ? n : <Power of={k} />}
        </span>
      ))}
    </>
  );
}
const Type = ({ of }: { of: Shape }) => (of.length ? <span className="ab-unbroken">({of.join(", ")})</span> : <>of the trivial group</>);

/** The boxes of an abelian group. A tap on a row cuts its last box, and a bracket for each whole row above it counts a factor p. */
export default function Cut() {
  const [rows, setRows] = useState<Shape>([4, 2, 2, 0]);
  const [cut, setCut] = useState([0, 2]);
  const [steps, setSteps] = useState<number[]>([]);
  const shape = [...rows].sort((a, b) => b - a).filter(Boolean);
  const arcs = pairs(cut);
  const rest = left(shape, cut);
  const total = same(shape, cut);
  const tap = (i: number) => setCut(cut.includes(i) ? cut.filter((j) => j !== i) : [...cut, i].sort((a, b) => a - b));
  const begin = (s: Shape, done: number[]) => {
    setRows(s);
    setCut([]);
    setSteps(done);
  };
  const x = 40 + (shape[0] ?? 0) * W;
  const end = (i: number) => 24 + shape[i] * W;
  const mid = (i: number) => TOP + i * W + W / 2 - 2;
  return (
    <>
      <p>
        The rows have{" "}
        {rows.map((r, i) => (
          <span key={i}>
            {i > 0 && (i === rows.length - 1 ? " and " : ", ")}
            <Scrub value={r} min={0} max={5} px={24} label={`Boxes in the ${PLACES[i]} row`} on={(v) => begin(rows.map((o, j) => (j === i ? v : o)), [])} />
          </span>
        ))}{" "}
        boxes. Tap a row to cut its last box.
      </p>
      <div className="duo">
        <svg viewBox="0 0 400 220" className="art" role="group" aria-label={`Rows of ${shape.join(", ") || "no"} boxes`}>
          {shape.map((r, i) => (
            <g
              key={i}
              className="ab-row"
              role="button"
              tabIndex={0}
              aria-pressed={cut.includes(i)}
              aria-label={`Row ${i + 1}, ${r} ${r === 1 ? "box" : "boxes"}`}
              onClick={() => tap(i)}
              onKeyDown={(e) => {
                if (e.key !== "Enter" && e.key !== " ") return;
                e.preventDefault();
                tap(i);
              }}
            >
              <rect x={14} y={TOP + i * W - 1} width={x - 20} height={W - 2} rx={6} className="hit" />
              {Array.from({ length: r }, (_, k) => (
                <rect key={k} x={20 + k * W} y={TOP + i * W} width={W - 4} height={W - 4} rx={5} className={k === r - 1 && cut.includes(i) ? "ab-gone" : "bar"} />
              ))}
            </g>
          ))}
          {arcs.map(([j, i], k) => {
            const turn = x + 14 * k;
            return <path key={`${j},${i}`} d={`M${end(j)} ${mid(j)}H${turn - 8}q8 0 8 -8V${mid(i) + 8}q0 -8 -8 -8H${end(i)}`} className="ab-arc" />;
          })}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "17em" } as CSSProperties}>
          <p className="big">
            <Power of={arcs.length} /> {arcs.length === 0 ? "subgroup" : "subgroups"}
          </p>
          <p>
            {arcs.length === 0
              ? "No cut row has a whole row above it."
              : `There ${arcs.length === 1 ? "is one pair" : `are ${arcs.length} pairs`} of a cut row and a whole row above it.`}{" "}
            The quotient has the type <Type of={rest} />.
          </p>
          {total.length > 1 && (
            <p>
              With the other choices that leave this type there are <Sum of={total} />.
            </p>
          )}
          {steps.length > 0 && (
            <p>
              Cuts so far:{" "}
              {steps.map((k, i) => (
                <span key={i}>
                  {i > 0 && " · "}
                  <Power of={k} />
                </span>
              ))}
            </p>
          )}
        </div>
      </div>
      <div className="hands__acts">
        <button type="button" className="btn" disabled={cut.length === 0} onClick={() => begin([...rest, 0, 0, 0, 0].slice(0, 4), [...steps, arcs.length])}>
          Go on with what is left
        </button>
      </div>
    </>
  );
}
