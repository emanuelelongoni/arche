"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { enemy, forecasts, MOMENTS, told, type Told } from "./belief";
import "./choice.css";

const make = (f: (i: number) => boolean) => Array.from({ length: MOMENTS }, (_, i) => Number(f(i)));
const LAMPS = [
  { name: "every third", lamp: make((i) => i % 3 === 2) },
  { name: "a change", lamp: make((i) => (i < 11 ? i % 2 === 1 : i % 4 === 3)) },
  { name: "the enemy", lamp: enemy() },
];

const words = (v: number[]) => v.map((x) => (x ? "on" : "off")).join(" ");
/** A history in short: its beginning, and underlined the block that is repeated. */
const Short = ({ begin, block }: Told) => (
  <span className="lamps__told" role="img" aria-label={`${begin.length ? `${words(begin)}, then ` : ""}${words(block)} again and again`}>
    {begin.map((v, i) => (
      <i key={i} data-on={v || undefined} />
    ))}
    <span>
      {block.map((v, i) => (
        <i key={i} data-on={v || undefined} />
      ))}
    </span>
  </span>
);

/** A lamp at 24 moments, and a forecaster who believes the simplest history that fits the past. */
export default function Forecast() {
  const [lamp, setLamp] = useState(LAMPS[0].lamp);
  const [t, setT] = useState(5);
  const all = forecasts(lamp);
  const { belief, wrong } = all[t];
  const refuted = all.flatMap((f, i) => (i <= t && f.wrong ? [told(lamp.slice(0, i))] : []));
  const errors = refuted.length;
  const preset = LAMPS.findIndex((l) => l.lamp.every((v, i) => v === lamp[i]));
  const colour = (v: number) => (v ? "on" : "off");
  return (
    <>
      <div className="hands__acts">
        <Choose label="What the lamp does" names={LAMPS.map((l) => l.name)} at={preset} on={(i) => setLamp(LAMPS[i].lamp)} />
      </div>
      <p>
        The moment is <Scrub label="The moment" min={0} max={MOMENTS - 1} value={t} on={setT} />. Press a lamp to change it.
      </p>
      <div className="lamps">
        <span>the lamp</span>
        <div>
          {lamp.map((v, i) => (
            <button key={i} type="button" aria-label={`Moment ${i}: ${colour(v)}. Change it`} data-on={v || undefined} data-now={i === t || undefined} data-later={i > t || undefined} onClick={() => setLamp(lamp.map((w, j) => (j === i ? 1 - w : w)))} />
          ))}
        </div>
        <span>believed now</span>
        <div aria-hidden="true">
          {belief.map((v, i) => (
            <i key={i} data-on={v || undefined} data-now={i === t || undefined} data-later={i > t || undefined} />
          ))}
        </div>
        <span>errors so far</span>
        <div aria-hidden="true">
          {all.map((f, i) => (
            <b key={i}>{i <= t && f.wrong ? "×" : ""}</b>
          ))}
        </div>
      </div>
      <div className="lamps__refuted">
        <span>Refuted so far, one after the other. The part that is underlined is repeated for ever.</span>
        <div>{refuted.length ? refuted.map((h, i) => <Short key={i} {...h} />) : "none"}</div>
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "5.4em" } as React.CSSProperties}>
        <p className="big">
          The forecast is {colour(belief[t])}. {wrong ? "That is wrong." : "That is right."}
        </p>
        <p>
          {errors === 0 ? "No error" : errors === 1 ? "One error" : `${errors} errors`} up to now. {wrong ? t + 1 < MOMENTS ? "This belief is refuted. All later ones stand later in the row." : "This belief is refuted." : t + 1 < MOMENTS ? "The belief stays as it is." : ""}
        </p>
      </div>
    </>
  );
}
