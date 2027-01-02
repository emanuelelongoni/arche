"use client";

import { useRef } from "react";
import { Choose, Grip, Scrub, kept } from "../kit";
import { clamp } from "../numbers";
import { Frac } from "../nt-division/parts";
import { upTo } from "../nt-division/whole";
import { NUMBERS, convergents, digits, near, sqrt } from "./number";
import "../nt-digits/digits.css";
import "../nt-division/division.css";
import "./approx.css";

const FREE = upTo(100).filter((n) => !Number.isInteger(Math.sqrt(n)));
/** The reader's number: one with a name, or the root of n (which = 4). Where they stop, and which denominator they look at. */
const own = kept({ which: 0, n: 7, k: 3, q: 50 });
const FAR = 9;
const LAST = 120;
const [W, H, LEFT] = [600, 270, 12];

/** A small positive number in words that one can compare. */
const small = (v: number) => {
  if (v >= 0.0001) return v.toFixed(v < 0.001 ? 6 : 4);
  const e = Math.floor(Math.log10(v));
  return (
    <>
      {(v / 10 ** e).toFixed(1)} · 10<sup>−{-e}</sup>
    </>
  );
};

/** An irrational number of the reader's own: where to stop among its digits (`stop`), and all denominators in a row (`best`). */
export default function OwnNumber({ show = "stop" }: { show?: "stop" | "best" }) {
  const { which, n, k, q } = own.use();
  const svg = useRef<SVGSVGElement>(null);
  const v = which < 4 ? NUMBERS[which].v : sqrt(n);
  const name = which < 4 ? NUMBERS[which].name : `√${n}`;
  const d = digits(v, FAR + 2);
  const c = convergents(v, FAR + 2);
  const top = (
    <>
      <p>
        {show === "stop" ? "Choose a number" : "Your number"}: {which < 4 ? name : <>√<Scrub value={FREE.indexOf(n)} min={0} max={FREE.length - 1} px={9} label="Under the root" show={(i) => FREE[i]} on={(i) => own.set({ n: FREE[i] })} /></>}
        {show === "stop" ? (
          <>
            . Stop after <Scrub value={k + 1} min={1} max={FAR} px={26} label="How many digits are kept" on={(x) => own.set({ k: x - 1 })} /> {k ? "digits" : "digit"}.
          </>
        ) : (
          ". Pull the point along the denominators."
        )}
      </p>
      <Choose names={[...NUMBERS.map((x) => x.name), "a root"]} at={which} on={(i) => own.set({ which: i })} label="A number to begin with" />
    </>
  );
  if (show === "stop") {
    const { p, q: den } = c[k];
    const error = near(v, den).p === p ? near(v, den).d / den : Math.abs(Number(v) / 1e60 - p / den);
    const better = 1 / (2 * den) / error;
    const next = d[k + 1];
    return (
      <>
        {top}
        <div className="duo">
          <div className="nt-keep" style={{ "--keep": "6em" } as React.CSSProperties}>
            <div className="nt-row">
              <b>&nbsp;{d.slice(0, k + 1).join(", ")}&nbsp;</b> <span>{d.slice(k + 1).join(", ")}, …</span>
            </div>
            <p className="big" style={{ marginTop: "0.6em" }}>
              <Frac a={p} b={den} /> misses {name} by {small(error)}.
            </p>
          </div>
          <div className="duo__say" aria-live="polite" style={{ "--say": "15.7em" } as React.CSSProperties}>
            <p>
              The denominator {den} promises an error of at most {small(1 / (2 * den))}.{" "}
              {better < 1 ? "Here the promise is not even kept, for a larger integer is nearer." : better < 10 ? `The true error is ${better.toFixed(1)} times smaller.` : `The true error is about ${Math.round(better).toLocaleString("en")} times smaller.`}
            </p>
            <p>
              The next digit is {next}. So the error lies between <Frac a={1} b={`${next + 2} · ${den}²`} /> and <Frac a={1} b={`${next} · ${den}²`} />.{" "}
              {next >= 7 ? "The digit is large. This is a good place to stop." : next === 1 ? "The digit 1 is the smallest possible. If you go on by one digit, you gain at little cost." : ""}
            </p>
            {which === 2 && <p>All digits of the golden number are 1. No place to stop is much better than another.</p>}
          </div>
        </div>
      </>
    );
  }
  const all = upTo(LAST).map((i) => near(v, i + 1).d);
  const record = (i: number) => all.slice(0, i).every((x) => x > all[i]);
  const now = near(v, q);
  const before = all.slice(0, q - 1).indexOf(Math.min(...all.slice(0, q - 1))) + 1;
  const x = (i: number) => LEFT + ((i - 1) * (W - 2 * LEFT)) / (LAST - 1);
  const y = (e: number) => 30 + (H - 60) * 2 * e;
  const put = (to: number) => own.set({ q: clamp(Math.round(to), 1, LAST) });
  return (
    <>
      {top}
      <div className="duo">
        <svg ref={svg} viewBox={`0 0 ${W} ${H + 10}`} className="art" role="group" aria-label={`For each denominator q from 1 to ${LAST}, how far q times the number is from an integer`}>
          <path className="axis" d={`M${LEFT} 30H${W - LEFT}`} />
          {all.map((e, i) => (
            <path key={i} className="nt-stem" data-on={record(i) || undefined} data-now={i + 1 === q || undefined} d={`M${x(i + 1).toFixed(1)} ${Number(y(e).toFixed(1))}V30`} />
          ))}
          {all.map((e, i) => record(i) && (i === 0 || i > 5) && !upTo(12).some((s) => i + s + 1 < LAST && record(i + s + 1)) && (
            <text key={i} x={x(i + 1)} y={18}>
              {i + 1}
            </text>
          ))}
          <Grip svg={svg} x={Number(x(q).toFixed(1))} y={H - 6} now={q} min={1} max={LAST} kind="b" label="The denominator" move={(px) => put(1 + ((px - LEFT) * (LAST - 1)) / (W - 2 * LEFT))} nudge={(s) => put(q + s)} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15.7em" } as React.CSSProperties}>
          <p className="big">
            {q} · {name} misses {now.p} by {small(now.d)}.
          </p>
          <p>
            {q === 1
              ? "This is where one begins."
              : record(q - 1)
                ? `A record: no smaller denominator comes so near to an integer. And ${now.p}/${q} is a convergent of your number.`
                : <>The smaller denominator {before} does better: it misses by {small(all[before - 1])}.</>}
          </p>
          <p>Each line is as long as q times your number is away from the nearest integer. The dark lines are the records, and they are the denominators of convergents.</p>
        </div>
      </div>
    </>
  );
}
