"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { dec } from "../numbers";
import { Pieces, Say, about } from "../prob-shared/parts";
import { errors } from "./truth";

const GIVEN = [
  { name: "one far, two near", t: [3, 0, 0] },
  { name: "all at 0", t: [0, 0, 0] },
  { name: "all a little away", t: [1, -1, 1] },
  { name: "all far", t: [4, 4, -4] },
];
const NAMES = ["cat", "bridge", "book"];

/** Three true numbers and the factor a: the mean squared error of each coordinate and of all together. */
export default function OwnTruth() {
  const [t, put] = useState(GIVEN[0].t);
  const [a, by] = useState(1);
  const { each, total } = errors(t, a);
  /** A margin around 1, so that the error of the numerical integrals (below 1e-8) decides nothing. */
  const [worse, better] = [NAMES.filter((_, i) => each[i] > 1 + 1e-7), NAMES.filter((_, i) => each[i] < 1 - 1e-7)];
  const digits = (x: number) => (a > 0 && Math.abs(x - 1) < 0.005 ? 5 : 2);
  const saves = 3 - total;
  const number = (i: number) => <Scrub key={i} value={t[i]} min={-5} max={5} step={0.5} px={16} label={`True number for the ${NAMES[i]}`} show={(v) => dec(v, 1)} on={(v) => put(t.map((x, j) => (j === i ? v : x)))} />;
  return (
    <>
      <p>
        You know the three true numbers: {number(0)} for the cat, {number(1)} for the bridge, {number(2)} for the book. The factor <i>a</i> in the rule is <Scrub value={a} min={0} max={2.5} step={0.25} px={20} label="The factor a" show={(v) => dec(v)} on={by} />.
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.t.join() === t.join())} on={(i) => put(GIVEN[i].t)} label="True numbers to begin with" />
      <div className="duo">
        <Pieces
          full={Math.max(3.3, total)}
          rows={[...NAMES.map((name, i) => ({ name, parts: [0, 0, 0].map((_, j) => (i === j ? each[i] : 0)), says: dec(each[i], digits(each[i])), mark: 1 })), { name: "all three", parts: each, says: dec(total), mark: 3 }]}
        />
        <Say tall={7.7} narrow={7.7}>
          <p className="big">
            {a === 0 ? "You report the results as they are: 3." : Math.abs(saves) < 1e-9 ? "The total is 3, as without a correction." : saves > 0 ? `The total falls from 3 to ${saves < 0.005 ? "a little less" : about(total)}.` : `The total rises from 3 to ${about(total)}.`}
          </p>
          <p>
            {a === 0 ? "Each of the three has the mean squared error 1." : a > 2 ? "With a above 2 the correction is too large for every true value." : a === 2 ? "With a = 2 nothing is gained and nothing is lost in total, whatever the true numbers are." : worse.length ? `The ${worse.join(" and the ")} would have been estimated better alone.` : better.length === 3 ? "Here each of the three gains." : "At least one of the three is very close to 1."}
          </p>
        </Say>
      </div>
      <p className="lab">The dashed lines show the mean squared errors without a correction: 1 for each, and 3 for all.</p>
    </>
  );
}
