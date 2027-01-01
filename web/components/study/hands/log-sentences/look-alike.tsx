"use client";

import { useState } from "react";
import { Press, listed } from "../alg-shared/press";
import { Choose, Scrub } from "../kit";
import { alike, symmetries } from "./alike";
import "../alg-shared/small.css";

const TONES = ["var(--canopy)", "var(--other)", "var(--ink-3)", "#7a5aa6", "#2f7f8f", "#a1456b", "#8a6d1f"];

/** Houses in a round, some painted red. Those that a symmetry exchanges look alike, and no sentence tells them apart. */
export default function LookAlike() {
  const [n, setN] = useState(8);
  const [red, paint] = useState<boolean[]>(Array.from({ length: 12 }, (_, i) => i === 0));
  const [blind, setBlind] = useState(1);
  const own = red.slice(0, n);
  const hs = symmetries(n, own, !blind);
  const kind = alike(n, hs);
  const kinds = [...new Set(kind)];
  const [cx, cy, r] = [170, 170, 128];
  const count = own.filter(Boolean).length;
  const big = kinds.map((k) => kind.map((v, x) => (v === k ? x + 1 : 0)).filter(Boolean)).filter((o) => o.length > 1);
  return (
    <>
      <p>
        <Scrub value={n} min={3} max={12} label="Houses" on={setN} /> houses stand in a round. Press a house, and it is painted. What does one see from each house?
      </p>
      <Choose names={["which house comes next", "only its two neighbours"]} at={blind} on={setBlind} label="What one sees" />
      <div className="duo duo--even">
        <svg viewBox="0 0 340 340" className="art art--square" role="group" aria-label="Houses in a round" style={{ maxWidth: 400, margin: "0 auto" }}>
          <circle cx={cx} cy={cy} r={r} className="axis" fill="none" />
          {Array.from({ length: n }, (_, i) => {
            const t = (2 * Math.PI * i) / n - Math.PI / 2;
            const c = TONES[kinds.indexOf(kind[i]) % TONES.length];
            return (
              <Press key={i} x={cx + r * Math.cos(t)} y={cy + r * Math.sin(t)} pressed={own[i]} label={`House ${i + 1}, ${own[i] ? "painted" : "not painted"}`} on={() => paint(red.map((o, j) => (j === i ? !o : o)))}>
                <circle r={18} fill="var(--air-2)" stroke={c} strokeWidth={3} />
                {own[i] && <path d="M-9 -2L0 -10L9 -2V9H-9Z" fill="var(--miss)" transform="translate(0 0)" />}
                {!own[i] && <text style={{ fill: c, fontWeight: 600 }}>{String.fromCharCode(97 + kinds.indexOf(kind[i]))}</text>}
              </Press>
            );
          })}
          {!blind && <path d={`M${cx - 30} ${cy}A30 30 0 1 1 ${cx + 24} ${cy + 18}`} className="goal" markerEnd="" />}
          {!blind && <path d={`M${cx + 30} ${cy + 8}L${cx + 22} ${cy + 21}L${cx + 14} ${cy + 9}`} className="goal" />}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">{hs.length === 1 ? "Every house has a name." : hs.length === 2 ? "Two symmetries, with the one that moves nothing." : `${hs.length} symmetries, with the one that moves nothing.`}</p>
          <p>
            {hs.length === 1
              ? `Only the symmetry that moves nothing is left. Each house can be described by its way from ${count === 1 ? "the painted one" : "the painted ones"}.`
              : kinds.length === 1
                ? "All houses look alike. Whatever you say of one of them is true of every other."
                : big.length
                  ? `Alike are ${big.map((o) => listed(o)).join("; ")}, counted from the top. No sentence tells them apart.`
                  : ""}
          </p>
          <p>
            {kinds.length === 1 ? "One kind of house, so only two sets can be defined: none and all." : `${kinds.length} kinds of houses, so 2`}
            {kinds.length > 1 && <sup style={{ fontSize: ".62em", lineHeight: 0, verticalAlign: ".5em" }}>{kinds.length}</sup>}
            {kinds.length > 1 && ` = ${2 ** kinds.length} sets can be defined, of ${2 ** n}.`}
          </p>
        </div>
      </div>
    </>
  );
}
