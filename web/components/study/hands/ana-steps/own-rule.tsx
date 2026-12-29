"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { dec } from "../numbers";
import "./own-rule.css";
import { echo, moneyByRule, oneStep, otherZero, quiet } from "./steps";

const GIVEN = [
  { name: "The sharp rule", a: -4 },
  { name: "The plain rule", a: 1 },
  { name: "Two steps back", a: 0 },
];
const STEPS = [5, 10, 20, 40];
const T = 13;
/** Up to 9999 as a decimal number, and beyond as a power of ten. */
function Size({ v }: { v: number }) {
  if (v < 9999) return <>{v < 0.1 ? dec(v, 4) : dec(v, v < 10 ? 2 : 0)}</>;
  const p = Math.floor(Math.log10(v));
  return (
    <>
      {dec(v / 10 ** p, 0)} · 10<sup>{p}</sup>
    </>
  );
}

/** The reader's own rule with two old values, among those that are exact for 1, t and t²: its other zero, its echo and how it counts money. */
export default function OwnRule() {
  const [a, setA] = useState(-1);
  const w = otherZero(a);
  const row = echo(a, T + 1).slice(1);
  const most = Math.max(...row.map(Math.abs));
  const ok = quiet(a);
  const by = (v: number) => (v < 0 ? "− " : "+ ") + dec(Math.abs(v), 3).replace(/\.?0+$/, "");
  const number = (v: number) => dec(v, 3).replace(/\.?0+$/, "");
  return (
    <>
      <p>
        Take any number α for the last value. If the rule is to be exact for 1, <i>t</i> and <i>t</i>², the other three numbers follow. So here is your rule, with α = <Scrub value={a} min={-5} max={2.5} step={0.25} px={14} show={number} label="The number alpha" on={setA} />:
      </p>
      <p className="big own-rule">
        z<sub>k+2</sub> = {number(a)} z<sub>k+1</sub> {by(1 - a)} z<sub>k</sub> + h ({number(2 - a / 2)} f<sub>k+1</sub> {by(-a / 2)} f<sub>k</sub>)
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.a === a)} on={(i) => setA(GIVEN[i].a)} label="Rules to begin with" />
      <div className="duo">
        <svg viewBox="0 0 560 300" className="art" role="img" aria-label={`The echo of one error: ${row.slice(0, 6).map((v) => number(v)).join(", ")}`}>
          <path className="axis" d="M20 150H545" />
          {row.map((v, i) => {
            const y = 150 - (v / most) * 125;
            return (
              <g key={i}>
                <path className="hop hop-a" d={`M${35 + i * 41} 150V${y.toFixed(1)}`} style={{ strokeWidth: 5 }} />
                <circle cx={35 + i * 41} cy={y} r={6} className="dot-a" />
              </g>
            );
          })}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "16.5em" } as React.CSSProperties}>
          <p className="big">{ok ? "The echo stays bounded." : a === 2 ? "The echo grows slowly, without end." : "The echo explodes."}</p>
          <p>
            The zeros are 1 and {number(w)}. {a === 2 ? "So 1 is a double zero." : Math.abs(w) < 1 ? "The second one lies inside the unit circle." : w === -1 ? "The second one lies on the unit circle and is simple, so the echo never dies." : `The second one lies outside, and in the end each value is about ${number(w)} times the one before.`}
          </p>
          <p>
            For <i>y</i> = <i>t</i>³ one step errs by {number(oneStep(a))} <i>h</i>³{a === -4 ? ", that is, not at all" : ""}.
          </p>
          <p>
            Money after a year, wrong by{" "}
            {STEPS.map((n, i) => (
              <span key={n} style={{ whiteSpace: "nowrap" }}>
                {i > 0 && ", "}
                <Size v={Math.abs(Math.E - moneyByRule(a, n))} />
              </span>
            ))}{" "}
            in 5, 10, 20 and 40 steps.
          </p>
        </div>
      </div>
      <p className="lab">The picture shows what becomes of one small error if nothing else happens. It is drawn as large as fits: the first point is the error itself.</p>
    </>
  );
}
