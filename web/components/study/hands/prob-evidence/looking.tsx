"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { dec } from "../numbers";
import { Say, round } from "../prob-shared/parts";
import { logFortune, pValue } from "./tests";

const COINS = [
  { name: "a fair coin", p: 0.5 },
  { name: "heads with 0.55", p: 0.55 },
  { name: "heads with 0.4", p: 0.4 },
];
const LOOKS = 30;
/** The first hundred tosses are those of the text. They are given and not random, so the promise for the fortune says nothing about this game. */
const START = [59];
const X = (i: number) => 40 + (i * 540) / LOOKS;
/** Both scales are logarithms to the base 20: the p-value 1/20 and the fortune 20 are one step. */
const [P, R] = [(p: number) => 20 + Math.min(3, -Math.log(p) / Math.log(20)) * 45, (l: number) => 250 - Math.max(-1.4, Math.min(2.2, l / Math.log(20))) * 45];
const fortune = (l: number) => (Math.abs(l) < 1e-9 ? "1" : l > Math.log(1e4) ? "more than 10 000" : l < Math.log(0.001) ? "less than 0.001" : dec(Math.exp(l), l > Math.log(10) ? 0 : l < Math.log(0.1) ? 3 : 2));

/** Hundreds of tosses, one after the other, with the p-value and the fortune of a bet after each. */
export default function Looking() {
  const [coin, choose] = useState(0);
  const [rival, bet] = useState(0.6);
  const [heads, put] = useState(START);
  const [given, give] = useState(true);
  const toss = (all: number[]) => {
    put(all);
    if (!all.length) give(false);
  };
  const totals = heads.map((_, i) => heads.slice(0, i + 1).reduce((a, b) => a + b, 0));
  const p = totals.map((k, i) => pValue(100 * (i + 1), k));
  const l = totals.map((k, i) => logFortune(100 * (i + 1), k, rival));
  const n = heads.length;
  const stop = p.findIndex((x) => x < 0.05);
  const rich = l.findIndex((x) => x >= Math.log(20) - 1e-12);
  const more = (times: number) => {
    const add = Array.from({ length: Math.min(times, LOOKS - n) }, () => Array.from({ length: 100 }, () => +(Math.random() < COINS[coin].p)).reduce((a, b) => a + b, 0));
    toss([...heads, ...add]);
  };
  return (
    <>
      <Choose
        names={COINS.map((c) => c.name)}
        at={coin}
        on={(i) => {
          choose(i);
          toss([]);
        }}
        label="The coin, which only you know"
      />
      <p>
        The rival, fixed before the first toss, says that heads has the chance{" "}
        <Scrub
          value={rival}
          min={0.3}
          max={0.8}
          step={0.05}
          px={20}
          label="Chance of heads that the rival names"
          show={(v) => dec(v)}
          on={(v) => {
            bet(Math.round(v * 100) / 100);
            toss([]);
          }}
        />
        .
      </p>
      <div className="duo">
        <svg viewBox="0 0 600 340" className="art" role="img" aria-label={n ? `p-value ${dec(p[n - 1], 3)}, fortune ${fortune(l[n - 1])}` : "No tosses yet"}>
          <path className="axis" d={`M40 20V155M40 ${R(2.2 * Math.log(20))}V${R(-1.4 * Math.log(20))}`} />
          <path className="guide" d={`M40 ${P(0.05)}H580M40 ${R(Math.log(20))}H580`} />
          <text x={580} y={P(0.05) - 8} style={{ textAnchor: "end" }}>
            p-value 0.05
          </text>
          <text x={580} y={R(Math.log(20)) - 8} style={{ textAnchor: "end" }}>
            fortune 20
          </text>
          <path className="pb-line pb-line--other" d={`M40 20${p.map((v, i) => `L${round(X(i + 1))} ${round(P(v))}`).join("")}`} />
          <path className="pb-line" d={`M40 ${R(0)}${l.map((v, i) => `L${round(X(i + 1))} ${round(R(v))}`).join("")}`} />
          {n > 0 && <circle className="dot-b" r={7} cx={round(X(n))} cy={round(P(p[n - 1]))} />}
          {n > 0 && <circle className="dot-a" r={7} cx={round(X(n))} cy={round(R(l[n - 1]))} />}
        </svg>
        <div>
          <Say tall={13.9} narrow={18.8}>
            {n ? (
              <>
                <p className="big">
                  {totals[n - 1]} heads in {100 * n} tosses: <span style={{ whiteSpace: "nowrap" }}>p-value</span> {p[n - 1] < 0.001 ? "below 0.001" : dec(p[n - 1], 3)}, fortune {fortune(l[n - 1])}.
                </p>
                <p>
                  {stop < 0 ? "The patient researcher has not seen a p-value below 0.05 yet, and goes on." : `The patient researcher stopped after ${100 * (stop + 1)} tosses and published${coin ? "" : ", although the coin is fair"}.`}{" "}
                  {rival === 0.5 ? "The rival says the same as the hypothesis, so your fortune never changes." : rich < 0 ? "The fortune has not reached 20." : `The fortune reached 20 after ${100 * (rich + 1)} tosses${coin ? "" : given ? ". The promise does not speak of this game, since its first hundred tosses were given" : ". Before the first toss the chance of this was at most 1/20"}.`}
                </p>
              </>
            ) : (
              <>
                <p className="big">Nothing has been tossed.</p>
                <p>You begin with the fortune 1.</p>
              </>
            )}
          </Say>
          <p className="hands__acts">
            <button type="button" className="btn btn--primary" disabled={n >= LOOKS} onClick={() => more(1)}>
              A hundred tosses
            </button>
            <button type="button" className="btn" disabled={n >= LOOKS} onClick={() => more(LOOKS)}>
              Up to {100 * LOOKS}
            </button>
            <button type="button" className="btn" onClick={() => toss([])}>
              Begin again
            </button>
          </p>
        </div>
      </div>
    </>
  );
}
