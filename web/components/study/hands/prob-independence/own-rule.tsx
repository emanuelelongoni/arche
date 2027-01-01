"use client";

import { useState } from "react";
import { Choose, signed } from "../kit";
import { gcd } from "../numbers";
import { Fr, Pieces, Say } from "../prob-shared/parts";
import { fortune, LAST, reached, sums, when } from "./rule";
import "../prob-chance/chance.css";
import "./independence.css";

const RULES = [
  { name: "always four tosses", stop: when(() => false) },
  { name: "after the first win", stop: when((w) => w.endsWith("H")) },
  { name: "as soon as I am ahead", stop: when((w) => fortune(w) > 0) },
  { name: "not at all", stop: when(() => true) },
];
const same = (a: Set<string>, b: Set<string>) => a.size === b.size && [...a].every((w) => b.has(w));
// The sixteen last places stand in two rows, so that they do not touch.
const Y = (w: string) => 20 + 50 * w.length + (w.length === LAST && w.endsWith("H") ? 19 : 0);
const X = (w: string) => {
  let x = 165;
  [...w].forEach((c, i) => (x += (c === "H" ? 1 : -1) * (158 / 2 ** (i + 1))));
  return x;
};
const sixteenths = (n: number) => (n ? `${n / gcd(n, 16)}${n % 16 ? `/${16 / gcd(n, 16)}` : ""}` : "0");
const Part = ({ n }: { n: number }) => (n === 0 ? <>0</> : <Fr n={n / gcd(n, 16)} d={16 / gcd(n, 16)} />);

/** The tree of four tosses, in which the reader says where to go home. Every rule without a look into the future is such a choice. */
export default function OwnRule() {
  const [stop, put] = useState(RULES[2].stop);
  const s = sums(stop);
  const places = reached(stop);
  const press = (w: string) => {
    const next = new Set([...stop].filter((v) => !v.startsWith(w) || v === w));
    if (!next.delete(w)) next.add(w);
    put(next);
  };
  return (
    <>
      <Choose names={RULES.map((r) => r.name)} at={RULES.findIndex((r) => same(r.stop, stop))} on={(i) => put(RULES[i].stop)} label="Rules to begin with" />
      <div className="duo">
        <svg viewBox="0 0 330 250" className="art" role="group" aria-label="A tree of four tosses. Tails goes to the left and heads to the right.">
          {places.map(({ word: w }) => w && <path key={w} className="pc-floor" d={`M${X(w.slice(0, -1))} ${Y(w.slice(0, -1))}L${X(w)} ${Y(w)}`} />)}
          {places.map(({ word: w, end }) => {
            const f = fortune(w);
            const last = w.length === LAST;
            const act = last ? {} : { role: "button", tabIndex: 0, "aria-pressed": end, "aria-label": `Go home ${w ? `after ${w}` : "before the first toss"}, with ${signed(f)}`, onClick: () => press(w), onKeyDown: (e: React.KeyboardEvent) => { if (e.key === "Enter" || e.key === " ") { e.preventDefault(); press(w); } } };
            return (
              <g key={w || "start"} className={`${last ? "" : "pi-node "}pi-node${end ? (f > 0 ? " pi-node--ahead" : f < 0 ? " pi-node--behind" : " pi-node--end") : ""}`} transform={`translate(${X(w)} ${Y(w)})`} style={last ? { cursor: "default" } : undefined} {...act}>
                <circle r={last ? 9.4 : 13} />
                <text y={4.5}>{signed(f)}</text>
              </g>
            );
          })}
        </svg>
        <Say tall={15} narrow={21}>
          <p className="big">The average win is {signed(s.win)}.</p>
          <Pieces full={12} rows={[{ name: "good evenings", parts: [s.won], says: sixteenths(s.won) }, { name: "bad evenings", parts: [0, 0, s.lost], says: `${s.lost ? "−" : ""}${sixteenths(s.lost)}` }]} />
          <p>
            You go home ahead with the chance <Part n={s.ahead} />, after <Part n={s.tosses} /> tosses on average.
          </p>
          <p>{stop.has("") ? "This is the only way to lose nothing for certain." : "Each place knows only the way that leads to it. So every rule you can click is a rule one can follow."}</p>
        </Say>
      </div>
    </>
  );
}
