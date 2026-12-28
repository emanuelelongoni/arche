"use client";

import { useMemo, useState, type CSSProperties } from "react";
import { Choose, Scrub } from "../kit";
import { dec } from "../numbers";
import { width, wire } from "./ripples";
import "./ripples.css";

const S = 420;
const K = 138;
const r1 = (v: number) => Math.round(v * 10) / 10;
const NAMED = [
  { name: "few ripples", n: 10, r: 2 },
  { name: "many ripples", n: 80, r: 2 },
  { name: "a little longer", n: 40, r: 1.05 },
  { name: "nothing to add", n: 40, r: 1 },
];

/** A round wire that becomes longer by ripples: the reader chooses how many there are and what they add. */
export default function Wire() {
  const [{ n, r }, set] = useState({ n: 10, r: 2 });
  const { d, far } = useMemo(() => {
    const w = wire(n, r, n > 60 ? 24 : 48);
    return { d: `M${w.points.map(([x, y]) => `${r1(S / 2 + K * x)} ${r1(S / 2 - K * y)}`).join("L")}Z`, far: w.far };
  }, [n, r]);
  const swing = r === 1 ? 0 : (width(r) * 180) / Math.PI;
  const cent = far * 100;
  // The two outermost directions, drawn from one point, with the old direction between them.
  const ray = (deg: number, l: number) => `M60 0L${r1(60 + l * Math.sin((deg * Math.PI) / 180))} ${r1(-l * Math.cos((deg * Math.PI) / 180))}`;
  return (
    <>
      <p>
        A round wire gets <Scrub value={n} min={6} max={160} px={5} label="Number of ripples" on={(v) => set({ n: v, r })} /> ripples, which make it{" "}
        <Scrub value={r} min={1} max={3} step={0.05} px={9} label="How many times as long" show={(v) => dec(v, 2)} on={(v) => set({ n, r: Math.round(v * 20) / 20 })} /> times as long. Pull at the numbers.
      </p>
      <Choose names={NAMED.map((x) => x.name)} at={NAMED.findIndex((x) => x.n === n && x.r === r)} on={(i) => set(NAMED[i])} label="An example" />
      <div className="duo">
        <svg viewBox={`0 0 ${S} ${S}`} className="art ripples" role="img" aria-label={`A circle with ${r === 1 ? "no" : n} ripples.`}>
          <circle className="old" cx={S / 2} cy={S / 2} r={K} />
          <path className="new" d={d} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "17em" } as CSSProperties}>
          <svg viewBox="-10 -76 140 84" className="ripples ripples__fan" role="img" aria-label={`The old direction, and the two directions that lie ${Math.round(swing)} degrees beside it.`}>
            <path className="new" d={ray(-swing, 64)} />
            <path className="new" d={ray(swing, 64)} />
            <path className="old" d={ray(0, 70)} />
          </svg>
          {r === 1 ? (
            <>
              <p className="big">Nothing moves.</p>
              <p>The wire has the wanted length already, so its direction need not swing.</p>
            </>
          ) : (
            <>
              <p className="big">No point moves by more than {cent < 9.9 ? dec(Math.ceil(cent * 10) / 10, 1) : Math.ceil(cent)}% of the radius.</p>
              <p>
                The direction swings by up to {Math.round(swing)}° to each side. {swing > 90 ? "So at times the wire even runs backwards. " : ""}This does not depend on the number of ripples.
              </p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
