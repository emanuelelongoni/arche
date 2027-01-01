"use client";

import { useState } from "react";
import { Dial, Sheet } from "../geo-conics/parts";
import { H, W } from "../geo-helly/field";
import { Choose } from "../kit";
import { dec } from "../numbers";
import { average, LONG } from "./sums";
import "./averaging.css";

const MOST = 128;

/** Averages over longer and longer stretches of the whole numbers. */
export default function OwnMean() {
  const [k, choose] = useState(1);
  const [long, stretch] = useState(8);
  const [from, start] = useState(0);
  const f = LONG[k].f;
  const values = Array.from({ length: MOST }, (_, i) => average(f, from, i + 1));
  const [lo, hi] = k === 0 ? [-1, 1] : k === 1 ? [0, 1] : [0, 128];
  const x = (n: number) => 24 + ((W - 48) * Math.log2(n)) / 7;
  const y = (a: number) => H - 60 - ((H - 120) * (a - lo)) / (hi - lo);
  const now = values[long - 1];
  return (
    <>
      <Choose names={LONG.map((l) => l.name)} at={k} on={choose} label="The function" />
      <div style={{ marginTop: 16 }}>
        <Dial id="long" label={`A stretch of ${long} ${long === 1 ? "number" : "numbers"}`} value={long} min={1} max={MOST} on={stretch} />
        <Dial id="from" label={`It begins at ${from}`} value={from} min={0} max={64} on={start} />
      </div>
      <div className="duo duo--even">
        <Sheet says={`The averages over stretches that begin at ${from}, from the length 1 to the length ${MOST}`}>
          {(k === 2 ? [0, 64, 128] : k === 1 ? [0, 0.5, 1] : [-1, 0, 1]).map((a) => (
            <g key={a}>
              <line className="axis" x1={24} x2={W - 24} y1={y(a)} y2={y(a)} />
              <text className="mark" style={{ fontSize: 15 }} x={26} y={y(a) - 6}>
                {a < 0 ? "−1" : a}
              </text>
            </g>
          ))}
          <path className="run" d={"M" + values.map((a, i) => `${x(i + 1).toFixed(1)} ${y(a).toFixed(1)}`).join("L")} />
          <circle className="now" cx={x(long)} cy={y(now)} r={6} />
        </Sheet>
        <div className="duo__say" aria-live="polite">
          <p className="big">The average is {dec(now, 3)}.</p>
          <p>{["It comes near to 0, wherever the stretch begins.", "For longer and longer stretches it goes back and forth, near to one third and near to two thirds, and does not settle down.", "It grows without end. And if the stretch begins one place later, the average grows by one."][k]}</p>
          <p>Each doubling of the length is one step of the same width to the right.</p>
        </div>
      </div>
    </>
  );
}
