"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import "./contract.css";

const END = 2.4;
const KITCHEN = [
  { name: "tea", at: (p: number, t: number) => p * Math.exp(-t) },
  { name: "tea, backwards", at: (p: number, t: number) => p * Math.exp(t) },
  { name: "the bucket that runs out", at: (p: number, t: number) => Math.max(0, Math.sqrt(p) - t) ** 2 },
];
const [L, S, B, H, HIGH] = [60, 840, 330, 300, 6];
const X = (t: number) => L + (t / END) * S;
const Y = (x: number) => B - (x / HIGH) * H;

/** Two true films of one law with first pictures of the reader's own. How far apart are they later? */
export default function TwoFilms() {
  const [which, setWhich] = useState(0);
  const [first, setFirst] = useState([3, 2]);
  const [t, setT] = useState(1);
  const svg = useRef<SVGSVGElement>(null);
  const { at } = KITCHEN[which];
  const [x, y] = first.map((p) => at(p, t));
  const start = Math.abs(first[0] - first[1]);
  const now = Math.abs(x - y);
  const line = (p: number) => {
    const pts = Array.from({ length: 241 }, (_, i) => (i / 240) * END).map((s) => [s, at(p, s)]).filter(([, v]) => v <= HIGH);
    return `M${pts.map(([s, v]) => `${X(s).toFixed(1)} ${Y(v).toFixed(1)}`).join("L")}`;
  };
  const put = (i: number, v: number) => setFirst(first.map((o, j) => (j === i ? clamp(Math.round(v * 4) / 4, 0, 5) : o)));
  const when = (v: number) => setT(clamp(Math.round(v * 20) / 20, 0, END));
  const empty = which === 2 && x === 0 && y === 0;
  const gone = which === 2 && start > 0 && now === 0;
  return (
    <>
      <p>Pull the two first pictures, and then the moment at which you compare.</p>
      <Choose names={KITCHEN.map((k) => k.name)} at={which} on={setWhich} label="The law" />
      <svg ref={svg} viewBox="0 0 960 380" className="art" role="group" aria-label="Two true films of the same law">
        <path className="axis" d={`M${L} ${B}H${L + S}M${L} ${B}V${B - H}`} />
        {first.map((p, i) => (
          <path key={i} className={`hop hop-${i ? "b" : "a"} film-now`} d={line(p)} />
        ))}
        <path className="guide" d={`M${X(t)} ${B}V${B - H}`} />
        {[x, y].map((v, i) => v <= HIGH && <circle key={i} className="found" cx={X(t)} cy={Y(v)} r={6} />)}
        {first.map((p, i) => (
          <Grip key={i} svg={svg} x={X(0)} y={Y(p)} now={p} min={0} max={5} kind={i ? "b" : "a"} label={`First picture ${i + 1}`} move={(_, py) => put(i, ((B - py) / H) * HIGH)} nudge={(d) => put(i, p + d / 4)} />
        ))}
        <Grip svg={svg} x={X(t)} y={B + 26} now={t} min={0} max={END} kind="a" label="The moment" move={(px) => when(((px - L) / S) * END)} nudge={(d) => when(t + d / 20)} />
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "8em" } as React.CSSProperties}>
        <p>
          At the beginning they are {dec(start, 2)} apart, and at the time {dec(t, 2)} they are {dec(now, now > 0 && now < 0.1 ? 4 : 2)} apart.
        </p>
        <p className="big">
          {start === 0 ? "They begin alike, and stay together." : gone ? "Both buckets are empty, and nobody can tell them apart." : which === 0 ? "They become more and more alike, but never the same." : which === 1 ? "They part as fast as the bound allows." : "They come together, and soon they will be the same."}
        </p>
        <p>
          {start > 0 &&
            (which < 2
              ? `With L = 1 the distance lies between ${dec(start * Math.exp(-t), 2)} and ${dec(start * Math.exp(t), 2)}. ${which ? "The upper bound is reached." : "The lower bound is reached."}`
              : empty
                ? `They ran out at ${dec(Math.sqrt(first[0]), 2)} and at ${dec(Math.sqrt(first[1]), 2)}. The empty bucket does not remember.`
                : "Here there is no L, and no bound from below: the distance can become 0.")}
        </p>
      </div>
    </>
  );
}
