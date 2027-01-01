"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { upTo } from "./maps";
import { count } from "./words";
import "./layers.css";

const PITCH = 110;
const y = (k: number) => 236 - k * 48;

/** Columns above the points of I, and one element chosen in each: a section, if there is one. */
export default function Columns() {
  const [{ sizes, pick }, set] = useState({ sizes: [2, 3, 1], pick: [0, 2, 0] });
  const n = sizes.length;
  const x = (i: number) => 300 + (i - (n - 1) / 2) * PITCH;
  const number = (to: number) => set({ sizes: upTo(to).map((i) => sizes[i] ?? 2), pick: upTo(to).map((i) => pick[i] ?? 0) });
  const height = (i: number, h: number) => set({ sizes: sizes.map((s, j) => (j === i ? h : s)), pick: pick.map((k, j) => (j === i ? Math.max(0, Math.min(k, h - 1)) : k)) });
  const choose = (i: number, k: number) => set({ sizes, pick: pick.map((o, j) => (j === i ? k : o)) });
  const empty = sizes.indexOf(0);
  const [sum, product] = [sizes.reduce((a, b) => a + b, 0), sizes.reduce((a, b) => a * b, 1)];
  return (
    <>
      <p>
        The set I has <Scrub value={n} min={0} max={4} px={26} label="Number of columns" on={number} /> {n === 1 ? "point" : "points"}
        {n > 0 && (
          <>
            , and the columns above {n === 1 ? "it" : "them"} have{" "}
            {sizes.map((s, i) => (
              <span key={i}>
                {i > 0 && (i === n - 1 ? " and " : ", ")}
                <Scrub value={s} min={0} max={4} px={26} label={`Height of column ${i + 1}`} on={(h) => height(i, h)} />
              </span>
            ))}{" "}
            {n === 1 && sizes[0] === 1 ? "element" : "elements"}
          </>
        )}
        . {sum > 0 && "Press an element to choose it in its column."}
      </p>
      <div className="duo">
        <svg viewBox="0 0 600 350" className="art layers" role="group" aria-label="The columns">
          {empty < 0 && n > 1 && <path className="edge" data-on="" d={`M${pick.map((k, i) => `${x(i)} ${y(k)}`).join("L")}`} />}
          {sizes.map((s, i) => (
            <g key={i}>
              <text x={x(i)} y={325} className="cap">
                {i + 1}
              </text>
              <circle cx={x(i)} cy={292} r={6} className="spot" />
              {!s && <circle cx={x(i)} cy={y(0)} r={16} className="hole" />}
              {upTo(s).map((k) => (
                <g
                  key={k}
                  className="point"
                  role="button"
                  tabIndex={0}
                  aria-pressed={pick[i] === k}
                  aria-label={`Element ${k + 1} of column ${i + 1}`}
                  data-tone={pick[i] === k ? "a" : undefined}
                  transform={`translate(${x(i)} ${y(k)})`}
                  onClick={() => choose(i, k)}
                  onKeyDown={(e) => {
                    if (e.key !== "Enter" && e.key !== " ") return;
                    e.preventDefault();
                    choose(i, k);
                  }}
                >
                  <circle r={24} className="hit" />
                  <circle r={pick[i] === k ? 11 : 8} className="spot" />
                </g>
              ))}
            </g>
          ))}
          {!n && (
            <text x={300} y={170} className="cap">
              no columns at all
            </text>
          )}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">{count(product, "section")}.</p>
          {!n ? (
            <p>There is nothing to choose, and one way to do nothing. The disjoint union has no element, and the product has one: the family without entries.</p>
          ) : (
            <>
              <p>
                {empty >= 0
                  ? `Column ${empty + 1} is empty, so nobody can choose there. ${sum ? "The other elements do not help: the product is empty." : "The product is empty."}`
                  : product === 1
                    ? "Every column has one element. So the choice is forced, and yours is the only section."
                    : `Your line is one of them. Each column is chosen without looking at the others${n > 1 ? `: ${sizes.join(" · ")} = ${product}` : ""}.`}
              </p>
              <p>
                The disjoint union has {n > 1 ? `${sizes.join(" + ")} = ` : ""}
                {count(sum, "element")}.
              </p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
