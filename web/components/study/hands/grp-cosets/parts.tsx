"use client";

import type { ReactNode } from "react";
import type { Group } from "./groups";
import { raise } from "./raised";
import { tight } from "./said";
import "./parts.css";

/** How an element looks: in the set that is spoken of (`on`), in a second one (`warm`), pale (`soft`), or crossed out (`out`). */
export type Look = "on" | "warm" | "soft" | "out" | undefined;

/** One element of a group, to be touched or only to be seen, with a small line `under` it if there is something to say. */
export function El({ g, x, look, ring, label, pressed, on, under, children }: { g: Group; x: number; look?: Look; ring?: boolean; label?: string; pressed?: boolean; on?: () => void; under?: ReactNode; children?: ReactNode }) {
  const inner = (
    <>
      {raise(children ?? tight(g, x))}
      {under !== undefined && <small>{raise(under)}</small>}
    </>
  );
  const kind = under === undefined ? "cel" : "cel cel--two";
  const long = tight(g, x).length > 5 || undefined;
  return on ? (
    <button type="button" className={kind} data-look={look} data-ring={ring || undefined} data-long={long} aria-label={label ?? g.names[x]} aria-pressed={pressed} onClick={on}>
      {inner}
    </button>
  ) : (
    <span className={kind} data-look={look} data-ring={ring || undefined} data-long={long}>
      {inner}
    </span>
  );
}

/** A row in which a set of elements is chosen: its name, and all elements of the group. */
export function PickSet({ g, name, set, look, on }: { g: Group; name: string; set: number[]; look: Look; on: (x: number) => void }) {
  return (
    <div className="cels" role="group" aria-label={`The elements of ${name}`}>
      <i className="cels__name" data-look={look}>
        {name}
      </i>
      <div>
        {g.names.map((_, x) => (
          <El key={x} g={g} x={x} look={set.includes(x) ? look : undefined} pressed={set.includes(x)} label={`${g.names[x]} in ${name}`} on={() => on(x)} />
        ))}
      </div>
    </div>
  );
}

/** A group cut into pieces, each in a frame of its own. */
export function Pieces({ all, label, under, off, children }: { all: number[][]; label: string; under?: ReactNode; off?: (piece: number[]) => boolean; children: (x: number, piece: number[]) => ReactNode }) {
  return (
    <div>
      <div className="cpieces" role="group" aria-label={label}>
        {all.map((p) => (
          <div key={p.join()} className="cpiece" data-off={off?.(p) || undefined}>
            {p.map((x) => children(x, p))}
          </div>
        ))}
      </div>
      {under && <p className="lab ckey">{raise(under)}</p>}
    </div>
  );
}
