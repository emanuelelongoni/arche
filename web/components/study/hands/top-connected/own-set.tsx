"use client";

import { Choose, kept } from "../kit";
import { type Cells, fold, folded, from, missing, name, pieces } from "./cells";
import "./own-set.css";

/** The reader's own part of the line. */
const own = kept<{ s: Cells }>({ s: from([2, 5], [7, 13]) });
const GIVEN = [
  { name: "one number taken out", s: from([2, 5], [7, 13]) },
  { name: "an interval", s: from([3, 12]) },
  { name: "two numbers", s: from([4, 4], [12, 12]) },
  { name: "both sides of 4", s: from([2, 6], [10, 14]) },
];
const [W, GAP] = [640, 72];
const at = (c: number) => (W - 8 * GAP) / 2 + (c / 2) * GAP;
/** For each cell: is it painted with the second colour? Everything beyond the first gap is. */
const paint = (s: Cells) => {
  const hole = missing(s);
  return s.map((_, c) => hole >= 0 && c > hole);
};
/** The missing numbers of a cell in words. */
const gone = (c: number) => (c % 2 ? `The numbers between ${(c - 1) / 2} and ${(c + 1) / 2} are` : `The number ${c / 2} is`);

function Row({ s, y, red, last = 16, flip }: { s: Cells; y: number; red: boolean[]; last?: number; flip?: (c: number) => void }) {
  const cells = s.map((on, c) => ({ on, c })).filter(({ c }) => c <= last);
  const number = (c: number) =>
    c % 2 === 0 && (
      <text key={c} x={at(c)} y={y + 40}>
        {c / 2}
      </text>
    );
  const draw = ({ on, c }: { on: boolean; c: number }) => {
    const k = `${on ? "in" : "out"}${on && red[c] ? " red" : ""}`;
    const shape =
      c % 2 ? <path className={`seg ${k}`} d={`M${at(c - 1) + 11} ${y}H${at(c + 1) - 11}`} /> : <circle className={`pt ${k}`} cx={at(c)} cy={y} r={8} />;
    if (!flip) return <g key={c}>{shape}</g>;
    return (
      <g key={c} className="cell" role="switch" aria-checked={on} tabIndex={0} aria-label={c % 2 ? `The numbers between ${(c - 1) / 2} and ${(c + 1) / 2}` : `The number ${c / 2}`} onClick={() => flip(c)} onKeyDown={(e) => (e.key === " " || e.key === "Enter") && (e.preventDefault(), flip(c))}>
        <rect className="hit" x={at(c) - 17.5} y={y - 24} width={35} height={c % 2 ? 48 : 72} rx={8} />
        {shape}
        {number(c)}
      </g>
    );
  };
  return (
    <>
      {cells.filter(({ c }) => c % 2).map(draw)}
      {cells.filter(({ c }) => c % 2 === 0).map(draw)}
      {!flip && cells.map(({ c }) => number(c))}
    </>
  );
}

function Alone({ s }: { s: Cells }) {
  const p = pieces(s);
  if (!p.length)
    return (
      <>
        <p className="big">Nothing is left.</p>
        <p>The empty set has one colouring only, which uses neither colour. But a connected space must have a point, so we do not call it connected.</p>
      </>
    );
  if (p.length === 1)
    return (
      <>
        <p className="big">In one piece.</p>
        <p>{p[0][0] === p[0][1] && p[0][0] % 2 === 0 ? `The number ${name(p[0][0])} is all there is. One point has one colour.` : "With two numbers it contains everything between them. So one colour goes from end to end."}</p>
      </>
    );
  const hole = missing(s);
  return (
    <>
      <p className="big">Not in one piece.</p>
      <p>
        {gone(hole)} missing. Below the gap all is green, above it all is orange, and nobody lives at the border.{p.length > 2 && " There are more gaps, but one is enough."}
      </p>
    </>
  );
}

function Below({ s }: { s: Cells }) {
  const [here, there] = [pieces(s).length, pieces(folded(s)).length];
  if (!here)
    return (
      <>
        <p className="big">Nothing goes nowhere.</p>
        <p>The image of the empty set is empty.</p>
      </>
    );
  if (here === 1)
    return (
      <>
        <p className="big">One piece above, one piece below.</p>
        <p>This had to be so. A painting of the image with two colours would give one of your set.</p>
      </>
    );
  if (there === 1)
    return (
      <>
        <p className="big">In pieces above, in one piece below.</p>
        <p>The map has closed the gaps. Behind some connected parts of the image lies a set that is not connected.</p>
      </>
    );
  return (
    <>
      <p className="big">In pieces above, and below as well.</p>
      <p>{gone(missing(folded(s)))} missing below. Each number above takes the colour of its image, so your set is painted too.</p>
    </>
  );
}

/** A part of the line: is it in one piece (`alone`), and what becomes of it under x ↦ |x − 4| (`image`)? */
export default function OwnSet({ show = "alone" }: { show?: "alone" | "image" }) {
  const { s } = own.use();
  const image = show === "image";
  const down = folded(s);
  const split = missing(down) >= 0;
  const red = image && split ? s.map((_, c) => paint(down)[fold(c)]) : image ? s.map(() => false) : paint(s);
  const flip = (c: number) => own.set({ s: s.map((on, i) => (i === c ? !on : on)) });
  return (
    <>
      <p>{image ? "Your set above, and below it the image under the map that sends x to |x − 4|." : "Touch a number, or a stretch between two numbers, to take it out or put it back."}</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.s.join() === s.join())} on={(i) => own.set({ s: GIVEN[i].s })} label="A set to begin with" />
      <svg viewBox={`0 0 ${W} ${image ? 218 : 84}`} className="art setline" role="group" aria-label={image ? "Your set and its image" : "Your set"}>
        {image &&
          s.map((on, c) => on && c % 2 === 0 && <path key={c} className="guide" d={`M${at(c)} 84L${at(fold(c))} 148`} />)}
        <Row s={s} y={30} red={red} flip={flip} />
        {image && <Row s={down} y={164} red={paint(down)} last={8} />}
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6.6em" } as React.CSSProperties}>
        {image ? <Below s={s} /> : <Alone s={s} />}
      </div>
    </>
  );
}
