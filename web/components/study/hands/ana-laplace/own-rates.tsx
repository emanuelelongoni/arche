"use client";

import { useRef, useState } from "react";
import { Choose } from "../kit";
import { dec } from "../numbers";
import { One, Say, back, graph, scale } from "../ana-ends/draw";
import { free, pays, price } from "./streams";

const GIVEN = [[1], [1, 2], [0.5, 1.5, 3], [0.5, 1, 2, 4]];
const NAMES = ["one rate", "two rates", "three rates", "four rates"];
const P = scale(0, 5, 30, 570);
const T = scale(0, 6, 30, 570);
const [LOW, HIGH] = [0.1, 5];
const number = (v: number) => dec(v, v < 1 ? 2 : 1).replace(/\.?0+$/, "");

/** A stream that costs nothing at the rates that the reader picks. */
export default function OwnRates() {
  const [rates, put] = useState(GIVEN[2]);
  const svg = useRef<SVGSVGElement>(null);
  const asked = [...new Set(rates)].sort((a, b) => a - b);
  const a = free(asked).map((v) => 100 * v);
  const root = (p: number) => Math.cbrt(price(a, p));
  const seen = Array.from({ length: 201 }, (_, i) => i / 200);
  const top = Math.max(...seen.map((s) => Math.abs(root(LOW + s * (HIGH - LOW)))));
  const most = Math.max(...seen.map((s) => Math.abs(pays(a, 6 * s))));
  const F = scale(-top, top, 150, 20);
  const Y = scale(-most, most, 340, 222);
  const n = asked.length;
  return (
    <>
      <p>A stream is hidden, and you may ask for its price at a few rates. Choose the rates.</p>
      <Choose names={NAMES} at={rates.length - 1} on={(i) => put(GIVEN[i])} label="How many rates you may ask for" />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 600 350" className="art" role="group" aria-label="Above, the price for every rate. Below, the payments">
          <text x={570} y={16} data-end="">
            the price at each rate
          </text>
          <path className="axis" d="M30 85H570M30 281H570" />
          <path className="pl-b" d={graph(root, LOW, HIGH, P, F, 300)} />
          {rates.map((p, i) => (
            <One key={i} svg={svg} along="x" x={P(p)} y={85} v={p} lo={0.1} hi={5} step={0.1} to={back(0, 5, 30, 570)} kind="b" label={`Rate number ${i + 1}`} on={(to) => put(rates.map((r, j) => (j === i ? to : r)))} />
          ))}
          <text x={570} y={200} data-end="">
            the payments, in time
          </text>
          <path className="pl-a" d={graph((t) => pays(a, t), 0, 6, T, Y, 240)} />
        </svg>
        <Say tall="16em">
          <p className="big">This stream costs 0 at {n === 1 ? "your rate" : n === 2 ? "both your rates" : `all ${["", "", "", "three", "four"][n]}`}.</p>
          <p>
            Nobody who asks only at {asked.map((p) => dec(p, 1)).join(", ").replace(/, ([^,]*)$/, " and $1")} can tell it from a stream that pays nothing. Rounded, it is
          </p>
          <p>
            {a.map((v, j) => (
              <span key={j} style={{ whiteSpace: "nowrap" }}>
                {j ? (v < 0 ? "− " : "+ ") : v < 0 ? "−" : ""}
                {number(Math.abs(v))}
                {j > 0 && (
                  <>
                    {" "}
                    <i>e</i>
                    <sup>−{j > 1 && j}<i>t</i></sup>
                  </>
                )}
                {j < a.length - 1 ? "" : "."}
              </span>
            )).flatMap((s, j) => (j ? [" ", s] : [s]))}
          </p>
          <p>{n < rates.length ? `You ask twice at the same rate, so you learn only ${n === 1 ? "one price" : `${n} prices`}.` : "For the upper line the cube roots of the prices are drawn, so that small prices can be seen."}</p>
        </Say>
      </div>
    </>
  );
}
