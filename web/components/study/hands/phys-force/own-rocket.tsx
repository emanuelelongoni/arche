"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { dec } from "../numbers";
import "../ana-rates/rates.css";
import { pieces, staged, stream } from "./bodies";

const GIVEN = [
  { name: "half fuel, one piece", f: 50, n: 1 },
  { name: "half fuel, 100 pieces", f: 50, n: 100 },
  { name: "nine tenths, 100 pieces", f: 90, n: 100 },
];
const COUNTS = [1, 2, 3, 4, 5, 10, 20, 50, 100, 1000];
const [L, W] = [20, 420];
const tons = (t: number) => (t < 10 ? dec(t, 1) : dec(t, 0));

function Pieces() {
  const [{ f, n }, put] = useState({ f: 50, n: 2 });
  const [gain, all] = [pieces(f / 100, n), stream(f / 100)];
  const at = (v: number) => (v / 3.2) * W;
  const shown = Math.min(n, 60);
  return (
    <>
      <p>
        <Scrub value={f} min={5} max={95} step={5} px={12} label="The part of the mass that is fuel, in percent" show={String} on={(v) => put({ f: v, n })} /> percent of the rocket is fuel, thrown out in{" "}
        <Scrub value={COUNTS.indexOf(n)} min={0} max={COUNTS.length - 1} px={24} label="The number of equal pieces" show={(i) => String(COUNTS[i])} on={(i) => put({ f, n: COUNTS[i] })} /> equal {n === 1 ? "piece" : "pieces, one after the other"}.
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.f === f && g.n === n)} on={(i) => put({ f: GIVEN[i].f, n: GIVEN[i].n })} label="A rocket to begin with" />
      <div className="duo">
        <svg viewBox="0 0 460 250" className="art art--square" role="img" aria-label={`The rocket gains ${dec(gain)} speeds of its gas. A steady stream would give ${dec(all)}.`}>
          <text x={L} y={24} style={{ textAnchor: "start" }}>
            the mass: fuel and the rest
          </text>
          <rect x={L} y={36} width={W} height={44} fill="none" className="guide" />
          <rect x={L} y={36} width={(f / 100) * W} height={44} className="under" />
          {shown > 1 && Array.from({ length: shown - 1 }, (_, i) => <path key={i} className="axis" d={`M${(L + ((i + 1) / shown) * (f / 100) * W).toFixed(1)} 36v44`} opacity={shown > 20 ? 0.4 : 1} />)}
          <text x={L} y={122} style={{ textAnchor: "start" }}>
            the gain, in speeds of the gas
          </text>
          <path className="axis" d={`M${L} 190H${L + W + 8}`} />
          {[0, 1, 2, 3].map((v) => (
            <g key={v}>
              <path className="axis" d={`M${L + at(v)} 190v7`} />
              <text x={L + at(v)} y={220}>
                {v}
              </text>
            </g>
          ))}
          <rect x={L} y={140} width={at(gain).toFixed(1)} height={38} className="under" />
          <path className="hop hop-b" d={`M${(L + at(all)).toFixed(1)} 132V190`} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">The rocket gains {dec(gain, 3)} times the speed of its gas.</p>
          <p>
            The upright line is a steady stream, {dec(all, 3)}. {n === 1 ? "One piece gives only the part of the mass that is thrown out." : `The last piece brings ${dec(1 / (1 - ((n - 1) * f) / 100 / n) , 1)} times as much as the first, for the rocket has become lighter.`}
          </p>
          <p>{gain > 1 ? "Now it is faster than its own gas, for somebody who saw it at rest." : all > 1 ? "A steady stream would make it faster than its own gas." : `Even a steady stream would not make it faster than its own gas. For this ${Math.ceil((1 - Math.exp(-1)) * 100)} percent of fuel are needed.`}</p>
        </div>
      </div>
    </>
  );
}

function Stages() {
  const [n, put] = useState(2);
  const { quotient, steps, gain } = staged(n);
  const H = 190;
  const wide = Math.min(46, W / n / 2 - 6);
  return (
    <>
      <p>A hundred tons, and one of them is what we want to send. In every stage eight ninths are fuel, and one ninth is tanks and engines. All stages have the same quotient.</p>
      <Choose names={["one stage", "two", "three", "four", "ten"]} at={[1, 2, 3, 4, 10].indexOf(n)} on={(i) => put([1, 2, 3, 4, 10][i])} label="The number of stages" />
      <div className="duo">
        <svg viewBox="0 0 460 270" className="art art--square" role="img" aria-label={`The mass at the beginning and at the end of each of ${n} stages`}>
          <path className="axis" d={`M${L} 222H${L + W}`} />
          {steps.map((s, i) => {
            const x = L + (i * W) / n + 4;
            return (
              <g key={i}>
                <rect x={x} y={222 - (s.full / 100) * H} width={wide} height={(s.full / 100) * H} className="weight" opacity={0.55} />
                <rect x={x + wide + 4} y={222 - (s.empty / 100) * H} width={wide} height={(s.empty / 100) * H} className="under" />
                {n < 5 && (
                  <>
                    <text x={x + wide / 2} y={246}>
                      {tons(s.full)}
                    </text>
                    <text x={x + wide * 1.5 + 4} y={246}>
                      {tons(s.empty)}
                    </text>
                  </>
                )}
              </g>
            );
          })}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">Together the gain is {dec(gain, 2)} times the speed of the gas.</p>
          <p>
            In {n === 1 ? "the only stage" : "each stage"} the mass falls to one part in {dec(quotient, 2)}, and this gives {dec(Math.log(quotient), 2)}. {n > 1 && "Then the empty stage is let go."}
          </p>
          <p>{n === 10 ? "More and more stages come nearer to 4.09, and no further. The metal has to be lifted too, until it is let go." : n === 1 ? "The empty tanks are dragged along to the end." : `One stage with the same fuel and metal gives ${dec(staged(1).gain, 2)}.`}</p>
        </div>
      </div>
    </>
  );
}

/** What a rocket gains: from its fuel in pieces, and with `stages` from letting go of what is empty. */
export default function OwnRocket({ show = "pieces" }: { show?: "pieces" | "stages" }) {
  return show === "stages" ? <Stages /> : <Pieces />;
}
