"use client";

import { Fragment } from "react";
import { Choose, kept } from "../kit";
import { say } from "../lin-det/parts";
import { left, losses, oddTwice, pairs } from "./chains";
import { Lengths } from "./parts";

const GIVEN = [
  { name: "2 and 1", l: [2, 1, 0, 0, 0] },
  { name: "3 and three zeros", l: [3, 1, 1, 1, 0] },
  { name: "4, 3, 2, 2", l: [4, 3, 2, 2, 0] },
  { name: "3, 3, 2, 1, 1", l: [3, 3, 2, 1, 1] },
];
const own = kept({ l: GIVEN[2].l });
const [DX, DY] = [58, 40];

/** Chains of the reader's own, joined to the chains of a square root: with the pairs (`pairs`), or with the falls of the ranks (`falls`). */
export default function OwnHalves({ show = "pairs" }: { show?: "pairs" | "falls" }) {
  const { l } = own.use();
  const two = pairs(l);
  const good = two.every((p) => p.fits);
  const bad = two.find((p) => !p.fits);
  const ranks = Array.from({ length: Math.max(...l) + 2 }, (_, k) => left(l, k));
  const c = losses(ranks);
  const j = oddTwice(c);
  let row = 0;
  return (
    <>
      <p>
        An operator <i>T</i> with chains of the lengths <Lengths of={l} on={(l) => own.set({ l })} />. Or take
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.l.join() === l.join())} on={(i) => own.set({ l: GIVEN[i].l })} label="Chains to begin with" />
      <div className="duo">
      <svg viewBox={`0 0 ${6 * DX + 30} ${5 * DY + 40}`} className="art chains" role="img" aria-label={`The pairs ${two.map((p) => (p.short ? `${p.long} and ${p.short}` : `${p.long} alone`)).join(", ")}`}>
        {two.map((p, i) => {
          const y = 22 + row * DY + i * 10;
          row += p.short ? 2 : 1;
          const x = (n: number) => 30 + n * DX;
          return (
            <Fragment key={i}>
              {p.fits && p.long + p.short > 1 && <path className="chains__join" d={`M${Array.from({ length: p.long + p.short }, (_, n) => `${x(n >> 1)} ${y + (n % 2) * DY}`).join("L")}`} />}
              {[p.long, p.short].flatMap((m, r) =>
                Array.from({ length: m }, (_, n) => (
                  <Fragment key={`${r}${n}`}>
                    {n + 1 < m && <path className="chains__step" d={`M${x(n) + 13} ${y + r * DY}h${DX - 27}m-7 -5l7 5l-7 5`} />}
                    <circle className={p.fits ? "chains__dot" : "chains__lost"} cx={x(n)} cy={y + r * DY} r={8} />
                  </Fragment>
                )),
              )}
            </Fragment>
          );
        })}
      </svg>
      <div aria-live="polite" className="duo__say" style={{ "--say": "12em" } as React.CSSProperties}>
        <p className="big">{!two.length ? "The space is 0." : good ? <>There is a root, with chains of the length{two.length > 1 && "s"} {two.map((p) => p.long + p.short).join(", ")}.</> : "There is no root."}</p>
        {two.length > 0 &&
          (show === "falls" ? (
            <p>
              The ranks of 1, <i>T</i>, <i>T</i>² and so on are {ranks.join(", ")}. The falls are {c.join(", ")}.{" "}
              {good ? "No odd number stands there twice in a row." : `The odd number ${c[j - 1]} stands there twice in a row. In a square it would be a sum of two equal numbers.`}
            </p>
          ) : (
            <p>
              {good
                ? say("The root follows the zigzag. Two of its steps are one step of *T*.")
                : bad!.short
                  ? `Put in order, a chain of length ${bad!.long} comes together with one of length ${bad!.short}. The two halves of one chain differ by at most 1.`
                  : `A chain of length ${bad!.long} is left without a partner.`}{" "}
              {bad && (bad.long > 2 ? "Do more chains of length one help?" : "A chain of length one would be enough.")}
            </p>
          ))}
      </div>
      </div>
    </>
  );
}
