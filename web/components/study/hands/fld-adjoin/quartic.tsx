"use client";

import { useState } from "react";
import { Choose, Scrub, signed } from "../kit";
import { dec } from "../numbers";
import { factors, roots } from "./quartic-roots";
import "./adjoin.css";

const GIVEN = [
  { name: "the opening", c: [0, 1, 1] },
  { name: "a trap", c: [0, 0, 4] },
  { name: "four real roots", c: [-5, 0, 4] },
  { name: "two real roots", c: [0, -1, -1] },
];
const term = (v: number, x: string) => (Math.abs(v) < 5e-5 ? "" : `${v < 0 ? " − " : " + "}${Number.isInteger(Math.round(v * 1e6) / 1e6) ? (Math.abs(Math.round(v)) === 1 && x ? "" : Math.abs(Math.round(v))) : dec(Math.abs(v), 3)}${x}`);

/** A real polynomial of degree four of the reader's own, its roots, the middles of all pairs, and the pairs that give a real factor. */
export default function Quartic() {
  const [c, set] = useState(GIVEN[0].c);
  const [p, q, r] = c;
  const put = (i: number) => (v: number) => set(c.map((x, j) => (i === j ? v : x)));
  const zs = roots(p, q, r);
  const fs = factors(p, q, r);
  const pairs = zs.flatMap((a, i) => zs.slice(i + 1).map((b) => ({ m: [(a[0] + b[0]) / 2, (a[1] + b[1]) / 2], im: a[0] * b[1] + a[1] * b[0] })));
  const trap = pairs.some(({ m, im }) => Math.abs(m[1]) < 1e-6 && Math.abs(im) > 1e-6);
  const [W, H] = [360, 300];
  const u = 124 / Math.max(1.2, ...zs.map(([x, y]) => Math.max(Math.abs(x), Math.abs(y))));
  const at = (x: number, y: number) => ({ cx: Math.round((W / 2 + u * x) * 10) / 10, cy: Math.round((H / 2 - u * y) * 10) / 10 });
  const real = zs.filter((z) => z[1] === 0).length;
  // A small ring would disappear under the disc of a root (radius 8), so there it is drawn large.
  const covered = (m: number[]) => zs.some(([x, y]) => u * Math.hypot(x - m[0], y - m[1]) < 8);
  return (
    <>
      <p>
        X<sup>4</sup> + <Scrub value={p} min={-9} max={9} label="Coefficient of X squared" on={put(0)} show={signed} />X<sup>2</sup> + <Scrub value={q} min={-9} max={9} label="Coefficient of X" on={put(1)} show={signed} />X + <Scrub value={r} min={-9} max={9} label="The last coefficient" on={put(2)} show={signed} />
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.c.join() === c.join())} on={(i) => set(GIVEN[i].c)} label="A polynomial to begin with" />
      <div className="duo">
        <svg viewBox={`0 0 ${W} ${H}`} className="art" role="img" aria-label={`The four roots: ${zs.map(([x, y]) => `${dec(x)} ${y < 0 ? "−" : "+"} ${dec(Math.abs(y))} i`).join(", ")}`}>
          <path d={`M14 ${H / 2}H${W - 14}M${W / 2} 10V${H - 10}`} className="axis" />
          {pairs.map(({ m, im }, i) => (
            <circle key={i} {...at(m[0], m[1])} r={covered(m) ? 12 : 5.5} className={Math.abs(m[1]) < 1e-6 && Math.abs(im) < 1e-6 ? "dot-b" : "hole"} />
          ))}
          {zs.map(([x, y], i) => (
            <circle key={i} {...at(x, y)} r={8} className="dot-a" />
          ))}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "14em" } as React.CSSProperties}>
          <p className="big">{fs.length === 1 ? "One real factorisation." : `${["", "", "Two", "Three"][fs.length]} real factorisations.`}</p>
          {fs.map((f) => (
            <p key={f.y} className="adj__poly">
              (X<sup>2</sup>
              {term(-f.y, "X")}
              {term(f.u, "") || " + 0"})(X<sup>2</sup>
              {term(f.y, "X")}
              {term(f.v, "") || " + 0"})
            </p>
          ))}
          <p>These are all factorisations into two real factors X<sup>2</sup> + …, up to the order. Numbers with decimals are rounded.</p>
          <p>
            {trap
              ? "Two opposite roots have the sum 0, which is real. But their product is not real, so they give no real factor. The sum alone does not decide."
              : real === 4
                ? "All sums and all products are real, so every way to make two pairs is allowed."
                : "Not every way to make two pairs is allowed."}
          </p>
          <p>The rings are the middles of the six pairs. Several pairs may share one. The amber rings belong to pairs whose sum and product are both real. A large ring around a root is a middle at this root or very near it.</p>
        </div>
      </div>
    </>
  );
}
