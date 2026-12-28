"use client";

import { useRef } from "react";
import { Grip, Scrub, kept } from "../kit";
import { clamp, dec } from "../numbers";
import { arrival, area, lastDay } from "./powers";
import "./rates.css";

/** The power that the reader has chosen, and where the motion begins. Both ends of the line speak of the same law. */
const own = kept({ p: 1.5, a: 1 });
const [L, R, FLOOR, TOP, WIDE, HIGH] = [40, 440, 290, 20, 8, 2.5];
const X = (s: number) => L + (s / WIDE) * (R - L);
const Y = (v: number) => FLOOR - (Math.min(v, HIGH) / HIGH) * (FLOOR - TOP);
const times = (v: number) => (v >= 1000 ? Math.round(v).toLocaleString("en") : v >= 100 ? dec(v, 0) : v >= 10 ? dec(v, 1) : v >= 0.1 ? dec(v) : String(Number(v.toPrecision(2))));

/** A number of the text, with "about" before it if it is rounded. */
const told = (v: number) => (Math.abs(Number(times(v).replaceAll(",", "")) - v) < 1e-9 * v ? times(v) : `about ${times(v)}`);

/** The law x' = x^p out to infinity (`far`), and x' = −x^p down to the place of rest 0 (`rest`). */
export default function TwoEnds({ show = "far" }: { show?: "far" | "rest" }) {
  const { p, a } = own.use();
  const svg = useRef<SVGSVGElement>(null);
  const far = show === "far";
  const end = far ? lastDay(p, a) : arrival(p, a);
  const [from, to] = far ? [a, WIDE] : [0.02, a];
  const top = HIGH ** (-1 / p);
  const curve = (l: number, r: number) => Array.from({ length: 161 }, (_, i) => l + ((r - l) * i) / 160).map((s) => `${X(s).toFixed(1)} ${Y(s ** -p).toFixed(1)}`);
  const steps = Array.from({ length: 6 }, (_, i) => (far ? { said: `${2 ** i === 1 ? "" : 2 ** i} a to ${2 ** (i + 1)} a`, t: area(p, a * 2 ** i, a * 2 ** (i + 1)) } : { said: `a${i ? `/${2 ** i}` : ""} to a/${2 ** (i + 1)}`, t: area(p, a / 2 ** (i + 1), a / 2 ** i) }));
  const most = Math.max(...steps.map((s) => s.t));
  const ratio = far ? 2 ** (1 - p) : 2 ** (p - 1);
  const setA = (v: number) => own.set({ a: clamp(Math.round(v * 10) / 10, 0.5, 4) });
  const power = <Scrub value={p} min={0.1} max={3} step={0.1} label="The power in the law" show={(v) => dec(v, 1)} on={(v) => own.set({ p: Math.round(v * 10) / 10 })} />;
  const step = far ? "doubling" : "halving";
  return (
    <>
      <p>
        {far ? "The rate is a power of the state:" : "Now the same power pulls down to 0:"} <i>x</i>′ = {!far && "−"}
        <i>x</i>
        <sup>{power}</sup>, from <i>a</i> = <Scrub value={a} min={0.5} max={4} step={0.1} label="Where the motion begins" show={(v) => dec(v, 1)} on={setA} />.
      </p>
      <div className="duo">
        <svg ref={svg} viewBox="0 0 460 330" className="art art--square" role="group" aria-label={`The curve of one over s to the power ${dec(p, 1)}, and the area ${far ? "from a to the right" : "from 0 to a"}`}>
          <path className="under" d={`M${X(from).toFixed(1)} ${FLOOR}L${curve(from, to).join("L")}L${X(to).toFixed(1)} ${FLOOR}Z`} />
          <path className="law" d={`M${curve(top, WIDE).join("L")}`} />
          <path className="axis" d={`M${L} ${TOP - 10}V${FLOOR}H${R + 10}`} />
          {[0, 2, 4, 6, 8].map((s) => (
            <text key={s} x={X(s)} y={FLOOR + 32}>
              {s}
            </text>
          ))}
          <Grip svg={svg} x={X(a)} y={FLOOR} now={a} min={0.5} max={4} kind="a" label="Where the motion begins, on the line" move={(x) => setA(((x - L) / (R - L)) * WIDE)} nudge={(d) => setA(a + d / 10)} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": far ? "17em" : "20em" } as React.CSSProperties}>
          <p className="big">
            {far
              ? end < Infinity
                ? `The whole area is ${told(end)}. That is the time of the last day.`
                : "The area grows beyond every bound. There is no last day."
              : end < Infinity
                ? `It arrives at 0 after ${told(end)} units of time.`
                : "The area is infinite. It comes nearer and nearer to 0, and never arrives."}
          </p>
          <div className="halves" role="img" aria-label={`The times of six steps, each a ${step}`}>
            <p className="lab">How long each {step} takes, rounded</p>
            {steps.map((s) => (
              <div key={s.said}>
                <span>{s.said}</span>
                <i style={{ width: `${((s.t / most) * 100).toFixed(1)}%` }} />
                <b>{times(s.t)}</b>
              </div>
            ))}
          </div>
          <p style={{ marginTop: 10 }}>{p === 1 ? `All take equally long, and there is no end of them.` : `Each takes ${Number.isInteger(p) ? dec(ratio) : `about ${dec(ratio, ratio < 0.995 || ratio > 1.005 ? 2 : 3)}`} times as long as the one before${ratio < 1 ? ", so all together they have a finite sum" : ""}.`}</p>
        </div>
      </div>
      {!far && (
        <p style={{ minHeight: "3em" }}>
          {p === 1
            ? "With the power 1 neither end can be reached: by x′ = x there is no last day, and by x′ = −x there is no arrival."
            : p > 1
              ? `With the power ${dec(p, 1)} it is the other end that can be reached: by the law with the plus sign the last day comes after ${told(lastDay(p, a))} units of time.`
              : `With the power ${dec(p, 1)} the other end cannot be reached: by the law with the plus sign there is no last day.${p === 0.5 ? " This is the bucket, up to the unit of time." : ""}`}
        </p>
      )}
    </>
  );
}
