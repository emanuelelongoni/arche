"use client";

import { useMemo, useState } from "react";
import { Scrub } from "../kit";
import { dec } from "../numbers";
import { GAMMA, estimate } from "./factorials";
import "./series.css";

const [L, B, W, M] = [40, 300, 58, 15];

/** More and more corrections for the sum of 1/k. They help, and then they do harm. */
export default function TooMany() {
  const [n, setN] = useState(2);
  const [m, setM] = useState(1);
  const off = useMemo(() => Array.from({ length: M + 1 }, (_, k) => Math.abs(estimate(n, k) - GAMMA)), [n]);
  const best = off.indexOf(Math.min(...off));
  // Height: the number of digits that are right. Below the axis the error is larger than 1.
  const H = 22;
  const good = (v: number) => -Math.log10(v);
  const say = (v: number) => (v >= 0.001 ? (v < 1000 ? dec(v, v < 1 ? 4 : 1) : `about ${String(Number(v.toPrecision(1))).replace(/\B(?=(\d{3})+$)/g, "\u202f")}`) : `about 0.${"0".repeat(Math.floor(-Math.log10(v)))}${Math.max(1, Math.round(v * 10 ** Math.ceil(-Math.log10(v))))}`);
  return (
    <>
      <p>
        Euler’s constant from only <Scrub value={n} min={1} max={4} px={40} label="The number of terms" on={setN} /> {n === 1 ? "term" : "terms"} of 1 + ½ + ⅓ + ⋯, with <Scrub value={m} min={0} max={M} px={22} label="The number of corrections" on={setM} /> {m === 1 ? "correction" : "corrections"} after the half ends.
      </p>
      <svg viewBox="0 0 1000 440" className="art" role="img" aria-label="How good the result is for each number of corrections">
        <path className="axis" d={`M${L} ${B}H${L + (M + 1) * W}`} />
        {off.map((v, k) => {
          const g = Math.round(Math.max(-5, good(v)) * H * 10) / 10;
          return <rect key={k} className={k === m ? "column column-now" : "column"} x={L + k * W + 8} width={W - 16} y={g > 0 ? B - g : B} height={Math.abs(g)} />;
        })}
        {off.map((_, k) => (
          <text key={k} x={L + (k + 0.5) * W} y={436} textAnchor="middle">{k}</text>
        ))}
      </svg>
      <p className="cap">For each number of corrections: the higher the column, the smaller the error. Each unit upwards is one more digit. Below the line the error is larger than 1.</p>
      <div className="duo__say" aria-live="polite" style={{ "--say": "8em" } as React.CSSProperties}>
        <p>With {m} {m === 1 ? "correction" : "corrections"} the result is wrong by {say(off[m])}.</p>
        <p className="big">{m < best ? "Go on, it still gets better." : m === best ? "Stop here. This is as good as it gets." : "Too many. The corrections win."}</p>
        <p>The best number of corrections for {n === 1 ? "one term" : `${n} terms`} is {best}, and then the error is {say(off[best])}. {n < 4 ? "Whoever wants more takes more terms first." : ""}</p>
      </div>
    </>
  );
}
