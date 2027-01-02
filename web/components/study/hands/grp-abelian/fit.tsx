"use client";

import { useState, type CSSProperties } from "react";
import { Scrub } from "../kit";
import { Boxes } from "./boxes";
import { columns, fits, type Shape } from "./types";
import "./grp-abelian.css";

const NAMES = ["first", "second", "third"];
const sorted = (s: Shape) => [...s].sort((a, b) => b - a).filter(Boolean);
const raised = (s: string, k: number) => (
  <>
    <i>{s}</i>
    {k > 1 && <sup>{k}</sup>}
  </>
);

/** Two groups of the reader's choice for one prime: whether the second lies in the first, and what keeps it out. */
export default function Fit() {
  const [{ p, big, small }, set] = useState({ p: 2, big: [3, 1, 1], small: [2, 2, 0] });
  const [g, k] = [sorted(big), sorted(small)];
  const [cg, ck] = [columns(g), columns(k)];
  const bad = ck.findIndex((h, i) => h > (cg[i] ?? 0));
  const count = (c: Shape, upTo: number) => p ** c.slice(0, upTo).reduce((a, b) => a + b, 0);
  const list = (which: "big" | "small", s: Shape) =>
    s.map((r, i) => (
      <span key={i}>
        {i > 0 && " × "}
        <i>C</i>
        <sub>
          <Scrub value={r} min={0} max={5} px={22} label={`Boxes in the ${NAMES[i]} factor of ${which === "big" ? "G" : "K"}`} show={(v) => String(p ** v)} on={(v) => set({ p, big, small, [which]: s.map((o, j) => (j === i ? v : o)) })} />
        </sub>
      </span>
    ));
  return (
    <>
      <p>
        The prime is <Scrub value={[2, 3, 5].indexOf(p)} min={0} max={2} px={30} label="The prime" show={(i) => String([2, 3, 5][i])} on={(i) => set({ p: [2, 3, 5][i], big, small })} />.
      </p>
      <div className="duo">
        <svg viewBox="0 0 600 250" className="art" role="img" aria-label={`The rows of G are ${g.join(", ") || "none"}, and those of K are ${k.join(", ") || "none"}`}>
          <text x={20} y={34} data-start className="cap">
            G
          </text>
          <Boxes x={20} y={56} shape={g} inside={[]} w={50} h={50} />
          <text x={330} y={34} data-start className="cap">
            K
          </text>
          <Boxes x={330} y={56} shape={k} w={50} h={50} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as CSSProperties}>
          <p className="ab-list">
            <i>G</i> = {list("big", big)}
          </p>
          <p className="ab-list">
            <i>K</i> = {list("small", small)}
          </p>
          <p className="big">
            {fits(k, g) ? (
              <>
                <b>K</b> lies in <b>G</b>.
              </>
            ) : (
              <>
                <b>K</b> does not lie in <b>G</b>.
              </>
            )}
          </p>
          <p>
            {fits(k, g) ? (
              k.length ? (
                <>
                  Take generators <i>z</i> of the factors of <i>G</i>, the largest factor first. The powers{" "}
                  {k.map((r, i) => (
                    <span key={i}>
                      {i > 0 && ", "}
                      {raised("z", p ** (g[i] - r))}
                    </span>
                  ))}{" "}
                  of the {k.length > 1 ? `first ${k.length === 2 ? "two" : "three"}` : "first one"} generate a copy of <i>K</i>.
                </>
              ) : (
                <>The trivial group lies in every group.</>
              )
            ) : count(ck, bad + 1) > count(cg, bad + 1) ? (
              <>
                The column with the number {bad + 1} is too high. The equation {raised("x", p ** (bad + 1))} = <i>e</i> has {count(ck, bad + 1)} solutions in <i>K</i> and only {count(cg, bad + 1)} in <i>G</i>.
              </>
            ) : (
              <>
                The column with the number {bad + 1} is too high. From {raised("x", p ** bad)} = <i>e</i> to {raised("x", p ** (bad + 1))} = <i>e</i> the number of solutions grows by the factor {p ** ck[bad]} in <i>K</i> and by {p ** (cg[bad] ?? 0)} in <i>G</i>.
              </>
            )}
          </p>
        </div>
      </div>
    </>
  );
}
