"use client";

import { Fragment } from "react";
import { Choose, Scrub, kept } from "../kit";
import { say } from "../lin-det/parts";
import { fromLosses, left, losses } from "./chains";
import { Dots, Lengths } from "./parts";

const ROWS = [
  { name: "3, 2, 1", l: [3, 2, 1, 0] },
  { name: "one long chain", l: [6, 0, 0, 0] },
  { name: "four short ones", l: [1, 1, 1, 1] },
  { name: "3, 3, 1", l: [3, 3, 1, 0] },
];
const rows = kept({ l: ROWS[3].l, k: 1 });
const RANKS = [
  { name: "7, 5, 2, 0, 0", r: [7, 5, 2, 0] },
  { name: "7, 5, 3, 1, 0", r: [7, 5, 3, 1] },
  { name: "8, 4, 1, 1, 0", r: [8, 4, 1, 1] },
  { name: "5, 0, 0, 0, 0", r: [5, 0, 0, 0] },
];
const own = kept({ r: RANKS[1].r });
const powers = (k: number) => (
  <>
    <i>N</i>
    {k > 1 && <sup>{k}</sup>}
  </>
);
const list = (l: number[]) => (l.length > 1 ? `${l.slice(0, -1).join(", ")} and ${l.at(-1)}` : `${l[0]}`);

/** Chains of the reader's own that are pushed (`push`), or ranks of their own, for which the chains are found (`ranks`). */
export default function OwnChains({ show = "push" }: { show?: "push" | "ranks" }) {
  return show === "ranks" ? <Ranks /> : <Push />;
}

function Push() {
  const { l, k } = rows.use();
  const sorted = l.filter(Boolean).sort((a, b) => b - a);
  const n = left(l, 0);
  const now = left(l, k);
  const fall = left(l, k - 1) - now;
  return (
    <>
      <p>
        Chains of the lengths <Lengths of={l} on={(l) => rows.set({ l })} />. Push <Scrub value={k} min={0} max={6} px={24} label="Number of pushes" on={(k) => rows.set({ k })} /> times. Or take
      </p>
      <Choose names={ROWS.map((x) => x.name)} at={ROWS.findIndex((x) => x.l.join() === l.join())} on={(i) => rows.set({ l: ROWS[i].l })} label="Chains to begin with" />
      <div className="duo">
      <Dots rows={sorted} gone={k} label={`Chains of the lengths ${sorted.join(", ")}, after ${k} pushes`} />
      <div aria-live="polite" className="duo__say" style={{ "--say": "11em" } as React.CSSProperties}>
        {!n ? (
          <p className="big">No chain at all. The space is 0.</p>
        ) : (
          <>
            <p className="big">{k ? <>The rank of {powers(k)} is {now}.</> : `${n} vectors form the basis.`}</p>
            <p>
              {!k
                ? "Nothing has been pushed yet."
                : now
                  ? `The filled dots can still be reached. The last push has lost ${fall}, one for each chain with at least ${k} member${k > 1 ? "s" : ""}.`
                  : fall
                    ? say(`Now everything is 0. The last push has lost ${fall}, and the longest chain has the length ${k}.`)
                    : "Everything was 0 before the last push."}
            </p>
          </>
        )}
      </div>
      </div>
    </>
  );
}

function Ranks() {
  const { r } = own.use();
  const c = losses([...r, 0]);
  const up = c.findIndex((x) => x < 0);
  const more = c.findIndex((x, i) => i > 0 && x > c[i - 1]);
  const good = up < 0 && more < 0;
  const lengths = good ? fromLosses(c) : [];
  return (
    <>
      <p>
        Dimension <Scrub value={r[0]} min={1} max={9} px={20} label="The dimension" on={(n) => own.set({ r: [n, ...r.slice(1)] })} />
        {[1, 2, 3].map((k) => (
          <Fragment key={k}>
            , rank of {powers(k)} <Scrub value={r[k]} min={0} max={9} px={20} label={`The rank of the power ${k}`} on={(n) => own.set({ r: r.map((x, i) => (i === k ? n : x)) })} />
          </Fragment>
        ))}
        , and {powers(4)} = 0. Is there such an operator? Or take
      </p>
      <Choose names={RANKS.map((x) => x.name)} at={RANKS.findIndex((x) => x.r.join() === r.join())} on={(i) => own.set({ r: RANKS[i].r })} label="Ranks to begin with" />
      <div className="duo">
      <Dots columns={c.map((x) => Math.max(0, x))} label={`The losses ${c.join(", ")}, drawn as columns`} />
      <div aria-live="polite" className="duo__say" style={{ "--say": "11em" } as React.CSSProperties}>
        <p className="big">{good ? `Yes, with ${lengths.length === 1 ? "one chain" : "chains"} of the length${new Set(lengths).size > 1 ? "s" : ""} ${new Set(lengths).size > 1 ? list(lengths) : lengths[0]}.` : "No."}</p>
        <p>
          {up >= 0
            ? "A rank cannot rise. A further push loses something, or nothing."
            : more >= 0
              ? `The losses are ${list(c)}. Push ${more + 1} would lose more than push ${more}. The empty dots in its column would need a dot in front of them.`
              : say(`The losses are ${list(c)}. They stand as columns, and the rows are the chains. ${lengths.length > 1 ? "Every operator with these ranks has chains of these lengths." : "Every operator with these ranks is one single chain."}`)}
        </p>
      </div>
      </div>
    </>
  );
}
