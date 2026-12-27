"use client";

import type { KeyboardEvent, ReactNode } from "react";
import { upTo } from "./groups";
import "./parts.css";

export type Look = "on" | "soft" | "none" | undefined;

/** An element in a drawing, as a disc with its name. With `pick` it can be pressed. */
export function Disc({ x, y, name, look, now, label, pick }: { x: number; y: number; name: ReactNode; look?: Look; now?: boolean; label?: string; pick?: () => void }) {
  const key = (e: KeyboardEvent) => {
    if (e.key !== "Enter" && e.key !== " ") return;
    e.preventDefault();
    pick!();
  };
  const press = pick && { role: "button", tabIndex: 0, "aria-label": label, "aria-pressed": !!now, onClick: pick, onKeyDown: key };
  return (
    <g className="disc" transform={`translate(${x.toFixed(2)} ${y.toFixed(2)})`} data-look={look} data-now={now || undefined} {...press}>
      {pick && <circle r={21} className="hit" />}
      <circle r={16} className="disc__o" />
      <text y={6}>{name}</text>
    </g>
  );
}

/** A straight arrow between two discs, which keeps clear of both. */
export function Arrow({ from: [x, y], to: [u, v], head = true, look }: { from: [number, number]; to: [number, number]; head?: boolean; look?: Look }) {
  const l = Math.hypot(u - x, v - y);
  if (l < 1) return null;
  const at = (d: number, side = 0) => `${(x + ((u - x) * d - (v - y) * side) / l).toFixed(2)} ${(y + ((v - y) * d + (u - x) * side) / l).toFixed(2)}`;
  const end = l - 19;
  return <path className="stroke" data-look={look} d={`M${at(19)}L${at(end)}${head ? `M${at(end - 7, 4.5)}L${at(end)}L${at(end - 7, -4.5)}` : ""}`} />;
}

export const DIAL = 420;
/** Where the hour i stands on a dial with n hours, 0 at the top. */
export const hour = (i: number, n: number, r = n > 22 ? 184 : 172): [number, number] => {
  const t = (i / n) * 2 * Math.PI - Math.PI / 2;
  return [DIAL / 2 + r * Math.cos(t), DIAL / 2 + r * Math.sin(t)];
};
/** n elements on a circle, and what is drawn between them. */
export function Dial({ names, look, now, pick, label, children }: { names: string[]; look: (i: number) => Look; now?: number; pick?: (i: number) => void; label: string; children?: ReactNode }) {
  const n = names.length;
  return (
    <svg viewBox={`0 0 ${DIAL} ${DIAL}`} className="art art--square elements" role={pick ? "group" : "img"} aria-label={label}>
      {children}
      {upTo(n).map((i) => (
        <Disc key={i} x={hour(i, n)[0]} y={hour(i, n)[1]} name={names[i]} look={look(i)} now={i === now} label={names[i]} pick={pick && (() => pick(i))} />
      ))}
    </svg>
  );
}

const DIGITS = "⁰¹²³⁴⁵⁶⁷⁸⁹⁻";
/** A sentence with its exponents as real raised digits, because the font of the page has only some of the small ones. */
export const raised = (text: string): ReactNode =>
  text.split(new RegExp(`([${DIGITS}]+)`)).map((t, i) => (i % 2 ? <sup key={i}>{[...t].map((c) => "0123456789−"[DIGITS.indexOf(c)]).join("")}</sup> : t));

/** The elements side by side, to be put into a set or taken out again. */
export function Chips({ names, look, on, label }: { names: string[]; look: (i: number) => Look; on?: (i: number) => void; label: string }) {
  return (
    <div className="chips" role="group" aria-label={label}>
      {names.map((n, i) => (
        <button key={n} type="button" data-look={look(i)} aria-pressed={look(i) === "on"} onClick={() => on?.(i)}>
          {n}
        </button>
      ))}
    </div>
  );
}
