"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { D4, Q8, S3, residues, size, upTo } from "../grp-foundations/groups";
import { Chips } from "../grp-foundations/parts";
import { beside, count } from "../grp-foundations/said";

const GROUPS = [
  { h: D4, name: "symmetries of a square", x: 4, y: 5 },
  { h: Q8, name: "quaternions", x: 4, y: 1 },
  { h: S3, name: "permutations of 1, 2, 3", x: 3, y: 4 },
  { h: residues(12), name: "clock with 12 hours", x: 6, y: 3 },
];

/** Where shall the two generators a and b of V go? Three equations have to hold. */
export default function TwoChoices() {
  const [{ which, x, y }, put] = useState({ which: 0, x: GROUPS[0].x, y: GROUPS[0].y });
  const { h } = GROUPS[which];
  const n = (i: number) => h.names[i];
  const sum = which === 3;
  const t = (a: number, b: number) => (sum ? `${n(a)} + ${n(b)}` : beside(n(a), n(b)));
  const [xx, yy, xy, yx] = [h.times(x, x), h.times(y, y), h.times(x, y), h.times(y, x)];
  const good = !xx && !yy && xy === yx;
  const all = upTo(size(h));
  const ways = all.flatMap((a) => all.filter((b) => !h.times(a, a) && !h.times(b, b) && h.times(a, b) === h.times(b, a))).length;
  const kernel = [0, x, y, xy].filter((v) => v === 0).length;
  return (
    <>
      <Choose names={GROUPS.map((g) => g.name)} at={which} on={(i) => put({ which: i, x: GROUPS[i].x, y: GROUPS[i].y })} label="The group H" />
      <p className="lab">f(a) = x</p>
      <Chips names={h.names} look={(i) => (i === x ? "on" : undefined)} on={(i) => put({ which, x: i, y })} label="The value of a" />
      <p className="lab">f(b) = y</p>
      <Chips names={h.names} look={(i) => (i === y ? "on" : undefined)} on={(i) => put({ which, x, y: i })} label="The value of b" />
      <div className="duo duo--even">
        <ul className="holds" aria-live="polite">
          <li data-no={!!xx || undefined}>
            a² = e asks for {t(x, x)} = {n(0)}. {xx ? `It is ${n(xx)}.` : ""}
          </li>
          <li data-no={!!yy || undefined}>
            b² = e asks for {t(y, y)} = {n(0)}. {yy ? `It is ${n(yy)}.` : ""}
          </li>
          <li data-no={xy !== yx || undefined}>
            ab = ba asks for {t(x, y)} = {t(y, x)}. {xy === yx ? "" : `They are ${n(xy)} and ${n(yx)}.`}
          </li>
        </ul>
        <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
          <p className="big">{good ? "There is such a homomorphism." : "There is no such homomorphism."}</p>
          <p>
            {good
              ? `It sends ab to ${n(xy)}. ${kernel === 1 ? "The four values are different, so it is injective." : kernel === 4 ? "It is the trivial one." : `Two elements go to ${n(0)}, so it is not injective.`}`
              : !xx && !yy
                ? "Each choice alone would be allowed. Together they are not."
                : "Already one value alone is not allowed."}
          </p>
          <p>
            In all, {ways} of the {size(h) ** 2} choices of x and y give a homomorphism. {count(all.filter((a) => !h.times(a, a)).length, "element")} may stand for a or b alone.
          </p>
        </div>
      </div>
    </>
  );
}
