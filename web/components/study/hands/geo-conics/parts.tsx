"use client";

import type { ReactNode } from "react";
import { H, W } from "../geo-helly/field";
import "../geo-helly/helly.css";
import "./conics.css";

/** One number that the reader turns. */
export function Dial({ id, label, value, min, max, step = 1, on, says }: { id: string; label: ReactNode; value: number; min: number; max: number; step?: number; on: (x: number) => void; says?: string }) {
  return (
    <div className="dial">
      <label htmlFor={id}>{label}</label>
      <input id={id} type="range" min={min} max={max} step={step} value={value} aria-valuetext={says} onChange={(e) => on(Number(e.target.value))} />
    </div>
  );
}
export function Sheet({ says, children }: { says: string; children: ReactNode }) {
  return (
    <svg viewBox={`0 0 ${W} ${H}`} className="art art--square art--cut" role="img" aria-label={says}>
      {children}
    </svg>
  );
}
