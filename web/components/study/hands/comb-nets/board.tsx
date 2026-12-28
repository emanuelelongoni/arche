"use client";

import type { KeyboardEvent } from "react";
import { neighbours, type Line, type Tiles } from "./nets";
import "./nets.css";

export const letter = (t: number, first = 1) => "abcdefghijklm"[t - first];
export type Spot = [x: number, y: number];
/** Rounded, so that server and browser write the same digits. */
export const spot = (x: number, y: number): Spot => [Math.round(x), Math.round(y)];
export const onRing = (n: number, r = 150, cx = 230, cy = 200): Spot[] => Array.from({ length: n }, (_, i) => spot(cx + r * Math.sin((2 * Math.PI * i) / n), cy - r * Math.cos((2 * Math.PI * i) / n)));

export const pressed = (act: () => void) => ({
  role: "button",
  tabIndex: 0,
  onClick: act,
  onKeyDown: (e: KeyboardEvent) => {
    if (e.key !== "Enter" && e.key !== " ") return;
    e.preventDefault();
    act();
  },
});

/** The net with its tiles. A tile beside the hole can be pressed, and slides. */
export function Board({ at, lines, tiles, move, name = (t) => letter(t), number, box = [460, 400], out = (s) => away(at[s], [box[0] / 2, box[1] / 2]), lit = [], extra = [] }: { at: Spot[]; lines: Line[]; tiles: Tiles; move?: (from: number) => void; name?: (tile: number) => string; number?: (place: number) => string; box?: [number, number]; out?: (place: number) => Spot; lit?: number[]; extra?: Line[] }) {
  const hole = tiles.indexOf(-1);
  const near = neighbours(at.length, lines)[hole];
  const isNew = (l: Line) => extra.some(([a, b]) => a === l[0] && b === l[1]);
  return (
    <svg viewBox={`0 0 ${box[0]} ${box[1]}`} className="art art--square net" role="group" aria-label="The net and its tiles">
      {lines.map(([a, b]) => (
        <line key={`${a}-${b}`} x1={at[a][0]} y1={at[a][1]} x2={at[b][0]} y2={at[b][1]} className={isNew([a, b]) ? "net__line net__line--new" : "net__line"} />
      ))}
      {at.map(([x, y], s) => {
        const [u, v] = out(s);
        return (
          <g key={s}>
            <circle cx={x} cy={y} r={s === hole ? 23 : 25} className={s === hole ? "hole" : "net__under"} />
            {number && (
              <text x={u} y={v + 6} className="net__place">
                {number(s)}
              </text>
            )}
          </g>
        );
      })}
      {tiles.map((t, s) => {
        if (t < 0) return null;
        const can = move && near.includes(s);
        return (
          <g key={t} className={`tile${can ? " tile--can" : ""}${lit.includes(t) ? " tile--lit" : ""}`} style={{ transform: `translate(${at[s][0]}px, ${at[s][1]}px)` }} {...(can ? { ...pressed(() => move(s)), "aria-label": `Slide ${name(t)} into the hole` } : {})}>
            <circle r={23} />
            <text y={7}>{name(t)}</text>
          </g>
        );
      })}
    </svg>
  );
}

const away = ([x, y]: Spot, [cx, cy]: Spot): Spot => {
  const l = Math.hypot(x - cx, y - cy) || 1;
  return spot(x + ((x - cx) / l) * 41, y + ((y - cy) / l) * 41);
};

/** "a", "a and b", "a, b and c" */
export const list = (w: string[]) => (w.length < 2 ? w.join("") : `${w.slice(0, -1).join(", ")} and ${w.at(-1)}`);
export const times = (n: number, one: string, many = `${one}s`) => `${n} ${n === 1 ? one : many}`;
