"use client";

import { useRef, useState } from "react";
import { Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { coin, coins } from "./bank";
import "./series.css";

const [L, S, B, H] = [50, 860, 330, 180];
const EVEN = [25, 50, 75];

/** The reader chooses three dates for the interest. Which dates make the coin grow most? */
export default function PayDates() {
  const [d, set] = useState([10, 30, 90]);
  const svg = useRef<SVGSVGElement>(null);
  const put = (i: number, v: number) => set(d.map((o, j) => (j === i ? clamp(Math.round(v), (d[i - 1] ?? 0) + 1, (d[i + 1] ?? 100) - 1) : o)));
  const times = d.map((v) => v / 100);
  const X = (t: number) => L + t * S;
  const Y = (v: number) => B - (v - 1) * H;
  const levels = times.reduce((v, t, i) => [...v, v[i] * (1 + t - (times[i - 1] ?? 0))], [1]);
  const end = coin(times);
  const way = levels.map((v, i) => `${i ? "V" : `M${X(0)} `}${Y(v)}H${X(times[i] ?? 1)}`).join("") + `V${Y(end)}`;
  const best = coin(EVEN.map((v) => v / 100));
  const gaps = [...d, 100].map((v, i) => v - (d[i - 1] ?? 0));
  const money = coins(gaps);
  return (
    <>
      <p>This bank pays three times in the year and once at the end. For each part of the year it pays the same part of the hundred per cent. Pull the three dates.</p>
      <svg ref={svg} viewBox="0 0 960 380" className="art" role="group" aria-label="The coin during the year">
        <path className="axis" d={`M${L} ${B}H${L + S}`} />
        <path className="guide" d={`M${L} ${Y(best)}H${L + S}`} />
        <path className="hop hop-a" d={way} />
        <text x={L} y={374} textAnchor="middle">0</text>
        <text x={L + S} y={374} textAnchor="middle">1</text>
        {d.map((v, i) => (
          <Grip key={i} svg={svg} x={X(v / 100)} y={B} now={v} min={(d[i - 1] ?? 0) + 1} max={(d[i + 1] ?? 100) - 1} says={`after ${v} hundredths of the year`} kind="b" label={`Date ${i + 1}`} move={(x) => put(i, ((x - L) / S) * 100)} nudge={(s) => put(i, v + s)} />
        ))}
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7.5em" } as React.CSSProperties}>
        <p>
          The coin is multiplied by {gaps.map((g, i) => `${i === 0 ? "" : i === 3 ? " and " : ", "}${dec(1 + g / 100, 2)}`).join("")}. These four always add up to 5.
        </p>
        <p className="big">After the year you have {money.exact ? "" : "about "}{dec(money.v, 4)} coins.</p>
        <p>{gaps.every((g) => g === 25) ? "This is the most that four payments can bring. Every step to other dates loses something." : gaps.some((g, i) => i > 0 && Math.abs(g - gaps[i - 1]) > 1) ? "The dotted line shows the most that four payments can bring. Take two neighbouring factors that differ by at least 0.02, move the date between them by one step, so that they come closer, and you gain." : "You are nearly at the dotted line, the most that four payments can bring. No single step of a hundredth gains anything now. But a step that only exchanges two neighbouring factors loses nothing, and one or two such steps open the way."}</p>
      </div>
    </>
  );
}
