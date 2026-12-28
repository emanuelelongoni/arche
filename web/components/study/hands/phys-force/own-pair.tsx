"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { dec } from "../numbers";
import "../ana-rates/rates.css";
import { circles } from "./bodies";

const GIVEN = [
  { name: "two equal ones", m: 1 },
  { name: "1 : 4", m: 4 },
  { name: "Moon and Earth", m: 81, km: 384400, light: "Moon", heavy: "Earth", radius: 6371 },
  { name: "Jupiter and Sun", m: 1047, km: 778000000, light: "Jupiter", heavy: "Sun", radius: 695700 },
];
const [C, R] = [200, 178];
/** Two or three digits, as one says a distance. */
const said = (km: number) => Number(km.toPrecision(3)).toLocaleString("en-GB");

/** Two bodies on circles round their common centre, for the ratio of masses that the reader chooses. */
export default function OwnPair() {
  const [{ m, at }, put] = useState({ m: 4, at: 12 });
  const { light, heavy } = circles(m);
  const a = (2 * Math.PI * at) / 100 - 0.6;
  const [r1, r2] = [light * R, heavy * R];
  const real = GIVEN.find((g) => g.m === m && g.km);
  const big = 9 + 11 * Math.min(1, Math.log10(m) / 2);
  return (
    <>
      <p>
        One body has <Scrub value={m} min={1} max={2000} px={8} label="How many times as heavy the one body is" show={(v) => String(v)} on={(v) => put({ m: v, at })} /> {m === 1 ? "times the mass of the other, so both are equal" : "times the mass of the other"}. Let them run.
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.m === m)} on={(i) => put({ m: GIVEN[i].m, at })} label="Two bodies" />
      <div className="duo">
        <svg viewBox="0 0 400 400" className="art art--square" role="img" aria-label={`Two bodies on opposite sides of their common centre. The heavier one runs on a circle ${m} times smaller.`}>
          <circle cx={C} cy={C} r={r1.toFixed(1)} className="guide" />
          <circle cx={C} cy={C} r={r2.toFixed(1)} className="guide" />
          <path className="axis" d={`M${(C + r1 * Math.cos(a)).toFixed(1)} ${(C - r1 * Math.sin(a)).toFixed(1)}L${(C - r2 * Math.cos(a)).toFixed(1)} ${(C + r2 * Math.sin(a)).toFixed(1)}`} />
          <circle cx={(C - r2 * Math.cos(a)).toFixed(1)} cy={(C + r2 * Math.sin(a)).toFixed(1)} r={big.toFixed(1)} className="under" style={{ opacity: 0.8 }} />
          <circle cx={(C + r1 * Math.cos(a)).toFixed(1)} cy={(C - r1 * Math.sin(a)).toFixed(1)} r={9} className="weight" />
          <path className="hop hop-b" d={`M${C - 6} ${C - 6}l12 12m0 -12l-12 12`} />
        </svg>
        <div>
          <label className="zoom">
            Time
            <input type="range" min={0} max={100} value={at} aria-valuetext={`${at} percent of a turn`} onChange={(e) => put({ m, at: Number(e.target.value) })} />
          </label>
          <div className="duo__say" aria-live="polite" style={{ "--say": "14em" } as React.CSSProperties}>
            <p className="big">{m === 1 ? "Both run on the same circle, on opposite sides." : `The heavy one runs on a circle that is ${m} times smaller, and ${m} times as slowly.`}</p>
            <p>
              Its distance from the cross is {heavy >= 0.01 ? `${dec(heavy * 100, 1)} percent` : `${dec(heavy * 100, 3)} percent`} of the distance between the two.
            </p>
            {real && (
              <p>
                The {real.heavy === "Sun" ? "Sun and Jupiter are" : "Earth and the Moon are"} about {said(real.km!)} kilometres apart. So the centre of the {real.heavy} is about {said(real.km! * heavy)} kilometres away from the cross. Its own radius is {said(real.radius!)} kilometres, so the cross lies {real.km! * heavy < real.radius! ? "inside" : "just outside"} of it.
              </p>
            )}
          </div>
        </div>
      </div>
      <p className="lab" style={{ marginTop: 12 }}>The sizes of the two bodies in the picture mean nothing. The orbits are taken as circles.</p>
    </>
  );
}
