"use client";

import { useState } from "react";
import { Act, Said, round } from "../ana-shared/plot";
import { chance, ratios } from "./mass";

const P = 0.6;
const MOST = 2000;
const times = (l: number) => {
  const v = 2 ** Math.abs(l);
  return v < 10 ? v.toFixed(2) : v < 1e6 ? Math.round(v).toLocaleString("en").replaceAll(",", " ") : `10${[...String(Math.floor(Math.log10(v)))].map((c) => "⁰¹²³⁴⁵⁶⁷⁸⁹"[Number(c)]).join("")}`;
};

/** One of two coins is thrown again and again. How much better does the one explain the list than the other? */
export default function Coins() {
  const [seed, setSeed] = useState(1);
  const [n, setN] = useState(10);
  const [open, setOpen] = useState(false);
  const bent = chance(3 * seed + 1)() < 0.5;
  const { path, heads } = ratios(seed, n, P, bent);
  const now = path[n];
  const most = Math.max(4, ...path.map(Math.abs)) * 1.1;
  const [X, Y] = [(i: number) => 46 + (410 * i) / n, (l: number) => 130 - (112 * l) / most];
  const skip = Math.max(1, Math.floor(n / 400));
  const line = path.map((l, i) => [i, l]).filter(([i]) => i % skip === 0 || i === n);
  return (
    <>
      <div className="duo">
        <svg viewBox="0 0 470 262" className="art" role="img" aria-label={`The ratio after ${n} throws`}>
          <path className="axis" d="M46 130H460M46 14V246" />
          <path className="rl-a" d={`M${line.map(([i, l]) => `${round(X(i))} ${round(Y(l))}`).join("L")}`} />
          <circle className="rl-dot rl-dot--b" cx={round(X(n))} cy={round(Y(now))} r={5} />
          <text x={36} y={135} textAnchor="end">
            1
          </text>
          <text x={56} y={24} style={{ textAnchor: "start" }}>
            the bent coin explains it better
          </text>
          <text x={56} y={250} style={{ textAnchor: "start" }}>
            the fair coin explains it better
          </text>
        </svg>
        <Said tall="14em">
          <p>
            {n} throws, {heads} heads.
          </p>
          <p className="big">
            The {now >= 0 ? "bent" : "fair"} coin explains this list {times(now)} times as well as the other.
          </p>
          <p>{open ? `It was the ${bent ? "bent" : "fair"} coin.` : "Which coin is it?"}</p>
          <p className="hands__acts">
            <Act on={() => setN(Math.min(MOST, n + 10))} off={n >= MOST}>
              Throw 10 times
            </Act>
            <Act on={() => setN(Math.min(MOST, n + 200))} off={n >= MOST}>
              Throw 200 times
            </Act>
            <Act on={() => setOpen(true)} off={open}>
              Which coin was it?
            </Act>
            <Act
              on={() => {
                setSeed(seed + 1);
                setN(10);
                setOpen(false);
              }}
            >
              Draw a coin again
            </Act>
          </p>
        </Said>
      </div>
      <p className="lab">The height shows the ratio on a scale of factors: equal steps up are equal factors. The bent coin shows heads with the chance 3/5.</p>
    </>
  );
}
