"use client";

import type { ReactNode } from "react";
import { Choose } from "../kit";
import { type Group, type Subset, cyclesOf } from "./groups";
import "./board.css";

export type Mark = "on" | "found" | "other" | "pale" | undefined;

/** An element of a group: a button if something happens when it is pressed. */
export function Chip({ name, mark, now, on, label }: { name: ReactNode; mark?: Mark; now?: boolean; on?: () => void; label?: string }) {
  const look = { className: "chip", "data-mark": mark, "data-now": now || undefined, "aria-label": label };
  return on ? (
    <button type="button" aria-pressed={now} onClick={on} {...look}>
      {name}
    </button>
  ) : (
    <span {...look}>{name}</span>
  );
}

/** Sets of elements, each in a box. What the marks and tones mean is said by the sentences beside them. */
export function Boxes({ g, sets, label, head, mark, tone, now, at, onEl, onBox }: { g: Group; sets: Subset[]; label: string; head?: (i: number) => ReactNode; mark?: (x: number, i: number) => Mark; tone?: (i: number) => "on" | "pale" | undefined; now?: number; at?: number; onEl?: (x: number) => void; onBox?: (i: number) => void }) {
  return (
    <div className="boxes" role="group" aria-label={label}>
      {sets.map((s, i) => (
        <div key={i} className="boxes__one" data-tone={tone?.(i)} data-now={i === at || undefined}>
          {head &&
            (onBox ? (
              <button type="button" className="boxes__head" aria-pressed={i === at} onClick={() => onBox(i)}>
                {head(i)}
              </button>
            ) : (
              <span className="boxes__head">{head(i)}</span>
            ))}
          <div className="boxes__in">
            {s.map((x) => (
              <Chip key={x} name={g.names[x]} mark={mark?.(x, i)} now={x === now} on={onEl && (() => onEl(x))} />
            ))}
          </div>
        </div>
      ))}
    </div>
  );
}

/** A choice with its name before it. */
export function Pick({ what, ...rest }: { what: ReactNode; names: ReactNode[]; at: number; on: (i: number) => void; label: string }) {
  return (
    <div className="pick">
      <span className="lab">{what}</span>
      <Choose {...rest} />
    </div>
  );
}

export const and = (xs: ReactNode[]): ReactNode =>
  xs.map((x, i) => (
    <span key={i}>
      {i > 0 && (i < xs.length - 1 ? ", " : " and ")}
      {x}
    </span>
  ));
export const listed = (xs: (string | number)[]) => (xs.length < 2 ? String(xs[0] ?? "") : `${xs.slice(0, -1).join(", ")} and ${xs.at(-1)}`);
export const count = (n: number, one: string, many = `${one}s`) => `${n} ${n === 1 ? one : many}`;
/** The same at the beginning of a sentence. */
export const Count = (n: number, one: string, many = `${one}s`) => (n === 1 ? `One ${one}` : count(n, one, many));
/** A permutation of numbered things in words: 1 → 2 → 1, and 3 stays. */
export function ways(p: number[]): string {
  const c = cyclesOf(p);
  const go = c.filter((x) => x.length > 1).map((x) => [...x, x[0]].map((y) => y + 1).join(" → "));
  const stay = c.filter((x) => x.length === 1).map((x) => x[0] + 1);
  if (!go.length) return "nothing moves";
  return go.join(", ") + (stay.length ? `, and ${listed(stay)} ${stay.length === 1 ? "stays" : "stay"}` : "");
}
