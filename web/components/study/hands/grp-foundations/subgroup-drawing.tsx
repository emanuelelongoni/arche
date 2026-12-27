"use client";

import type { ReactNode } from "react";
import type { Drawn } from "./lattice";
import type { Look } from "./parts";
import "./subgroup-drawing.css";

const [W, STEP] = [420, 92];

/** The subgroups of a small group, larger ones higher. A dot can carry letters: `left` and `right` name what the reader has chosen. */
export function SubgroupDrawing({ d, name, text, look, mark, left, right, only, pick, label = "The subgroups" }: { d: Drawn; name: (i: number) => string; text: (i: number) => ReactNode; look?: (i: number) => Look; mark?: (i: number) => boolean; left?: (i: number) => string; right?: (i: number) => string; only?: (i: number) => boolean; pick?: (i: number) => void; label?: string }) {
  const place = (j: number): [number, number] => [d.at[j][0] * W, 30 + (d.top - d.at[j][1]) * STEP];
  const shown = (i: number) => !only || only(i);
  return (
    <svg viewBox={`0 0 ${W} ${60 + d.top * STEP}`} className="art art--square subs" role={pick ? "group" : "img"} aria-label={label}>
      {d.lines
        .filter(([a, b]) => shown(a) && shown(b))
        .map(([a, b]) => (
          <path key={`${a},${b}`} className="subs__line" d={`M${place(a).join(" ")}L${place(b).join(" ")}`} />
        ))}
      {d.all.map((_, i) =>
        shown(i) ? (
          <g
            key={i}
            className="subs__dot"
            transform={`translate(${place(i).join(" ")})`}
            data-look={look?.(i)}
            data-mark={mark?.(i) || undefined}
            {...(pick && {
              role: "button",
              tabIndex: 0,
              "aria-label": `${name(i)}${left?.(i) ? `, which is ${left(i)}` : ""}${right?.(i) ? `, which is ${right(i)}` : ""}`,
              onClick: () => pick(i),
              onKeyDown: (e: React.KeyboardEvent) => {
                if (e.key !== "Enter" && e.key !== " ") return;
                e.preventDefault();
                pick(i);
              },
            })}
          >
            <circle r={22} className="hit" />
            <circle r={17} className="subs__o" />
            <text y={6}>{text(i)}</text>
            {left?.(i) && (
              <text x={-27} y={-8} className="subs__tag subs__h">
                {left(i)}
              </text>
            )}
            {right?.(i) && (
              <text x={27} y={-8} className="subs__tag subs__k">
                {right(i)}
              </text>
            )}
          </g>
        ) : null,
      )}
    </svg>
  );
}
