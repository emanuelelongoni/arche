"use client";

import { Choose, Scrub, kept } from "../kit";
import { dec } from "../numbers";
import { area, finite, senses, smallCaps, where, type Block, type Place } from "./senses";
import "./own-block.css";

const sup = (t: string) => <sup>{t}</sup>;
const HIGH = [-1, 0, 0.5, 1, 2];
const LONG = [-2, -1, 0, 1];
const PLACE: Place[] = ["stays", "round", "away"];
/** The reader's own block, and the step at which one looks at it. */
const own = kept<Block & { n: number }>({ high: 0, long: -2, place: "round", n: 4 });

const Knobs = ({ b }: { b: Block }) => (
  <div className="knobs">
    <span>height</span>
    <Choose names={["1/n", "1", "√n", "n", <>n{sup("2")}</>]} at={HIGH.indexOf(b.high)} on={(i) => own.set({ high: HIGH[i] })} label="The height at the step n" />
    <span>length</span>
    <Choose names={[<>1/n{sup("2")}</>, "1/n", "1", "n"]} at={LONG.indexOf(b.long)} on={(i) => own.set({ long: LONG[i] })} label="The length at the step n" />
    <span>place</span>
    <Choose names={["begins at 0", "goes round in [0, 1)", "begins at n"]} at={PLACE.indexOf(b.place)} on={(i) => own.set({ place: PLACE[i] })} label="The place at the step n" />
  </div>
);

function Picture({ b, n }: { b: Block; n: number }) {
  const [from, long] = where(b, n);
  const wide = b.place === "round" ? 1 : b.place === "away" || b.long > 0 ? 26 : 1;
  const X = (x: number) => 20 + (Math.min(x, wide) / wide) * 680;
  const tall = n ** b.high;
  const y = 190 - Math.max(3, Math.min(1, tall / 4) * 170);
  const rects = from + long > 1 && b.place === "round" ? [[from, 1], [0, from + long - 1]] : [[from, from + long]];
  return (
    <svg viewBox="0 0 720 226" className="art" role="img" aria-label={`The block at the step ${n}: height ${dec(tall)}, length ${dec(long, 3)}`}>
      {rects.map(([l, r]) => (
        <rect key={l} className="block" x={X(l).toFixed(1)} y={y.toFixed(1)} width={Math.max(2, X(r) - X(l)).toFixed(1)} height={(190 - y).toFixed(1)} />
      ))}
      <path className="axis" d="M20 190H700" />
      <text x={20} y={220} data-start="">
        0
      </text>
      <text x={wide === 1 ? 696 : 660} y={220}>
        {wide === 1 ? "1" : "and so on"}
      </text>
      {tall > 4 && (
        <text x={X(from) > 480 ? X(from) - 12 : X(Math.min(wide, from + long)) + 12 > 560 ? 40 : X(from + long) + 12} y={y + 18} style={{ textAnchor: X(from) > 480 ? "end" : "start" }}>
          height {dec(tall, tall % 1 ? 1 : 0)}
        </text>
      )}
    </svg>
  );
}

const why = {
  points: (b: Block) =>
    b.high < 0
      ? "The heights tend to 0, so all values do, everywhere."
      : b.place === "away"
        ? "Sooner or later the block has left each point behind."
        : b.place === "stays"
          ? b.long < 0
            ? "Each point x > 0 is free as soon as the block is shorter than x."
            : "The block never leaves the points between 0 and 1."
          : b.long < -1
            ? "The lengths have a finite sum. So almost every point is hit only finitely often, although the block goes on for ever."
            : b.long < 0
              ? "The lengths 1, ½, ⅓, … have an infinite sum. So the block goes round for ever and hits each point again and again."
              : "The block covers everything at every step.",
  mean: (b: Block) => {
    const a = area(b);
    return a < 0 ? "Height times length tends to 0." : a === 0 ? "The area is 1 at every step." : "The area grows without bound.";
  },
  measure: (b: Block) => (b.high < 0 ? "From some step on no value is larger than ε." : area({ ...b, high: 0 }) < 0 ? "Only the points under the block are wrong, and its length tends to 0." : "The set where the value is at least 1 does not get small."),
};

/** The reader's own block: in which of the three senses it tends to 0 (`senses`), and what its caps carry (`caps`). */
export default function OwnBlock({ show = "senses" }: { show?: "senses" | "caps" }) {
  const { n, ...b } = own.use();
  const s = senses(b);
  const a = area(b);
  const rows = [
    ["at almost every point", s.points, why.points(b)],
    ["in the mean", s.mean, why.mean(b)],
    ["in measure", s.measure, why.measure(b)],
  ] as const;
  return (
    <>
      <p>
        {show === "senses" ? "Build your own block. Here is its step number " : "This is still your block, at the step number "}
        <Scrub value={n} min={1} max={24} label="The step n" on={(v) => own.set({ n: v })} />.
      </p>
      <Knobs b={b} />
      <Picture b={b} n={n} />
      {show === "senses" ? (
        <div className="duo__say" aria-live="polite" style={{ "--say": "10em", "--say-narrow": "18.5em" } as React.CSSProperties}>
          <div className="verdict">
            {rows.map(([name, yes, because]) => [
              <span key={name}>It tends to 0 {name}</span>,
              <b key={`${name}?`} data-no={!yes || undefined}>
                {yes ? "yes" : "no"}
              </b>,
              <span key={`${name}!`}>{because}</span>,
            ])}
          </div>
        </div>
      ) : (
        <div className="duo__say" aria-live="polite" style={{ "--say": "7em", "--say-narrow": "11em" } as React.CSSProperties}>
          <p className="big">{smallCaps(b) ? "Its large values carry little." : "Its large values carry too much."}</p>
          <p>
            {b.high <= 0
              ? "Nothing ever stands above the height 1, so the caps are empty for M = 1."
              : a < 0
                ? "Above a large height M stand only blocks with a large number n, and these have a small area."
                : `Above each height M there are whole blocks of area ${a === 0 ? "1" : "larger than 1"}, however large M is.`}{" "}
            {!finite(b)
              ? "But this block needs a line of infinite length, and there the theorem says nothing."
              : !s.measure
                ? "But the block does not tend to 0 in measure. So the theorem says nothing about it."
                : smallCaps(b)
                  ? "It tends to 0 in measure too. So by the theorem it tends to 0 in the mean."
                  : "It tends to 0 in measure. So by the theorem the caps are the only reason why it does not tend to 0 in the mean."}
          </p>
        </div>
      )}
    </>
  );
}
