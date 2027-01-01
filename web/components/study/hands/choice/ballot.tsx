"use client";

import { type Votes } from "./voting";
import "./choice.css";

export const NAMES = ["A", "B", "C", "D", "E", "F"];

/** Things on a circle and an arrow for each pair, which the reader can turn round. */
export function Ballot({ votes, on, mark, show }: { votes: Votes; on: (a: number, b: number) => void; mark: (i: number) => string | undefined; show: (i: number) => string }) {
  const n = votes.length;
  const r = n === 4 ? 118 : 128;
  const at = votes.map((_, i) => {
    const t = -Math.PI / 2 + (2 * Math.PI * (i + (n === 4 ? 0.5 : 0))) / n;
    return [160 + r * Math.cos(t), (n === 3 ? 182 : 160) + r * Math.sin(t)];
  });
  const pairs = votes.flatMap((_, a) => votes.flatMap((_, b) => (a < b ? [[a, b]] : [])));
  return (
    <svg viewBox="-12 -12 344 344" className="art ballot" role="group" aria-label="The things and the votes of their pairs">
      {pairs.map(([a, b]) => {
        const [win, lose] = votes[a][b] ? [a, b] : [b, a];
        const [[x, y], [u, v]] = [at[lose], at[win]];
        const d = Math.hypot(u - x, v - y);
        const [p, q] = [(u - x) / d, (v - y) / d];
        const [s, t] = [u - 27 * p, v - 27 * q];
        return (
          <g
            key={`${a}${b}`}
            className="ballot__pair"
            role="button"
            tabIndex={0}
            aria-label={`From ${NAMES[a]} and ${NAMES[b]}, ${NAMES[win]} is taken. Turn round`}
            onClick={() => on(a, b)}
            onKeyDown={(e) => {
              if (e.key !== "Enter" && e.key !== " ") return;
              e.preventDefault();
              on(a, b);
            }}
          >
            <path className="ballot__hit" d={`M${x + 30 * p} ${y + 30 * q}L${s} ${t}`} />
            <path className="ballot__arrow" d={`M${x + 24 * p} ${y + 24 * q}L${s - 8 * p} ${t - 8 * q}`} />
            <path className="ballot__head" d={`M${s + 2 * p} ${t + 2 * q}L${s - 13 * p + 7 * q} ${t - 13 * q - 7 * p}L${s - 13 * p - 7 * q} ${t - 13 * q + 7 * p}Z`} />
          </g>
        );
      })}
      {at.map(([x, y], i) => (
        <g key={i} className="ballot__thing" data-mark={mark(i)}>
          <circle cx={x} cy={y} r="22" />
          <text x={x} y={y + 7}>
            {show(i)}
          </text>
          <text className="ballot__name" x={160 + (x - 160) * (n === 4 ? 1.4 : 1.33)} y={(n === 3 ? 182 : 160) + (y - (n === 3 ? 182 : 160)) * (n === 4 ? 1.4 : 1.33) + 6}>
            {NAMES[i]}
          </text>
        </g>
      ))}
    </svg>
  );
}
