import type { ReactNode } from "react";
import { signed } from "../kit";
import { squares } from "./whole";

export const Frac = ({ a, b }: { a: ReactNode; b: ReactNode }) => (
  <span className="fr">
    <sup>{a}</sup>⁄<sub>{b}</sub>
  </span>
);
/** A few words that stay on one line. */
export const One = ({ children }: { children: ReactNode }) => <span style={{ whiteSpace: "nowrap" }}>{children}</span>;
export const count = (n: number, one: string, many = `${one}s`) => `${n} ${n === 1 ? one : many}`;
/** Once, 2 times, … */
export const often = (n: number) => (n === 1 ? "once" : n ? `${n} times` : "not at all");
export const and = (o: ReactNode[]) => (
  <>
    {o.map((x, i) => (
      <span key={i}>
        {i > 0 && (i === o.length - 1 ? " and " : ", ")}
        {x}
      </span>
    ))}
  </>
);
/** xa + yb, with the signs as one writes them. */
export const sum = (x: number, a: number, y: number, b: number) => `${signed(x)} · ${a} ${y < 0 ? "−" : "+"} ${Math.abs(y)} · ${b}`;

/** A rectangle of a by b, cut into squares, as large as it fits into the field at (x, y). */
export function Cut({ a, b, x = 0, y = 0, width, height, scale = Math.min(width / a, height / b) }: { a: number; b: number; x?: number; y?: number; width: number; height: number; scale?: number }) {
  return (
    <g className="cut" transform={`translate(${x} ${y})`}>
      {squares(a, b).map((s, i) => (
        <g key={i}>
          <rect data-at={s.at % 2} x={(s.x * scale).toFixed(2)} y={(s.y * scale).toFixed(2)} width={(s.side * scale).toFixed(2)} height={(s.side * scale).toFixed(2)} />
          {s.side * scale > 34 && (
            <text x={((s.x + s.side / 2) * scale).toFixed(2)} y={((s.y + s.side / 2) * scale + 6).toFixed(2)}>
              {s.side}
            </text>
          )}
        </g>
      ))}
    </g>
  );
}
