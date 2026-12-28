"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { dec } from "../numbers";
import { height, outcome, seen, tooMuch, weight, type Makers, type Wear } from "./errors";
import "./functions.css";

const WEARS: Wear[] = ["slow", "like", "fast"];
const [L, R, FLOOR, TOP] = [58, 440, 250, 40];
const X = (g: number) => L + ((g - 480) / 340) * (R - L);
const Y = (e: number) => FLOOR - (e / 100) * (FLOOR - TOP);

/** At most two decimals, with "about" before it if it is rounded. */
const told = (v: number, unit = "") => {
  const r = Math.round(v * 100) / 100;
  return `${Math.abs(r - v) < 1e-9 ? "" : "about "}${dec(r, 2).replace(/\.?0+$/, "")}${unit}`;
};

/** The reader's own weight wears off, and the scale has an update every year. */
export default function Updates() {
  const [n, setN] = useState(1);
  const [c, setC] = useState(100);
  const [wear, setWear] = useState<Wear>("like");
  const [makers, setMakers] = useState<Makers>("story");
  const h = height(makers, n);
  const x = weight(wear, c, n);
  const e = seen(makers, wear, c, n);
  const end = outcome(makers, wear, c);
  const small = e > 0 && e < 0.005;
  return (
    <>
      <div className="hands__acts">
        <Choose names={["the scale of the story", "a scale with a common bound"]} at={makers === "story" ? 0 : 1} on={(i) => setMakers(i ? "bound" : "story")} label="What the makers do" />
        <Choose names={["wears off slowly", "like the brass", "quickly"]} at={WEARS.indexOf(wear)} on={(i) => setWear(WEARS[i])} label="How fast your weight wears off" />
      </div>
      <p>
        In the year <i>n</i> your weight is 500 + <Scrub value={c} min={0} max={300} step={10} px={7} label="How many grams above 500 your weight has in the first year" on={setC} />
        {wear === "slow" ? " / √" : " / "}
        <i>n</i>
        {wear === "fast" && "²"} grams. Now it is the year <i>n</i> = <Scrub value={n} min={1} max={60} px={8} label="The year" on={setN} />.
      </p>
      <div className="duo">
        <svg viewBox="0 0 460 300" className="art art--square" role="img" aria-label={`The mistake of the scale in the year ${n}, a tent of the height ${told(h)} grams that begins at 500 grams, and your weight at ${told(x)} grams`}>
          <path className="guide" d={`M${L} ${Y(100)}H${R}`} />
          <path className="axis" d={`M${L} ${FLOOR}H${R + 6}M${L} ${FLOOR}V${TOP - 16}`} />
          <path className="af-line" d={`M${X(480)} ${FLOOR}H${X(500)}L${X(500 + 100 / n).toFixed(1)} ${Y(h).toFixed(1)}L${X(500 + 200 / n).toFixed(1)} ${FLOOR}H${R}`} />
          <path className="guide" d={`M${X(x).toFixed(1)} ${FLOOR}V${Y(tooMuch(makers, n, x)).toFixed(1)}`} />
          <circle cx={X(x).toFixed(1)} cy={Y(e).toFixed(1)} r={7} className="af-full--b" />
          <text x={L - 8} y={Y(100) + 6} className="af-right">
            100
          </text>
          <text x={L - 8} y={FLOOR + 6} className="af-right">
            0
          </text>
          {[500, 600, 700, 800].map((g) => (
            <text key={g} x={X(g)} y={FLOOR + 28}>
              {g}
            </text>
          ))}
          <text x={L + 8} y={TOP - 18} className="af-left">
            grams too much
          </text>
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
          <p>
            Your weight is {told(x, " grams")}, and the scale shows {e === 0 ? "exactly this" : small ? "a trace too much, less than 0.01 grams" : `${told(e, " grams")} too much`}. The greatest mistake of this year is {told(h, " grams")}.
          </p>
          <p className="big">
            {end.kind === "same"
              ? `Every year it is ${end.by} grams too much. ${end.by === 100 ? "You ride on the top of the tent." : "Your weight goes along with the tent."}`
              : end.kind === "exact"
                ? end.from === 1
                  ? "It is shown exactly in every year."
                  : `From the year ${end.from.toLocaleString("en")} on it is shown exactly.`
                : "The mistake for your weight goes to 0."}
          </p>
          <p>
            {makers === "bound"
              ? "With the common bound 100 / √n grams no weight whatever can do better than the greatest mistake, and this goes to 0."
              : end.kind === "same"
                ? "Let it wear off faster or more slowly, and the tent loses it."
                : c === 0
                  ? "A weight that stays at 500 grams never meets the tent."
                  : wear === "slow"
                    ? "Your weight comes down too slowly, and the tent runs away in front of it."
                    : wear === "fast"
                      ? "Your weight is too quick. It is always nearer to 500 grams than the top of the tent, and nearer in proportion from year to year."
                      : "It has the pace of the tent, and stays beside it all the time."}
          </p>
        </div>
      </div>
    </>
  );
}
