import { Fragment, type ReactNode } from "react";
import { signed } from "../kit";
import type { Vec } from "./lattices";
import { degree, trim, type Poly } from "./polynomials";
import "./mod-grid.css";

/** Points in words, as in "(3, −1)". */
export const pair = (v: readonly number[]) => `(${v.map(signed).join(", ")})`;

/** The whole points of a square from −n to n. `at` says where a point is drawn. */
export const plane = (n: number, step: number) => {
  const full = (2 * n + 1) * step;
  return { full, at: (v: Vec) => [(v[0] + n + 0.5) * step, (n + 0.5 - v[1]) * step] as const, from: (x: number, y: number): Vec => [Math.round(x / step - n - 0.5), Math.round(n + 0.5 - y / step)] };
};
export type Plane = ReturnType<typeof plane>;

export function Points({ n, on, p }: { n: number; on: (v: Vec) => boolean; p: Plane }) {
  const all = Array.from({ length: 2 * n + 1 }, (_, i) => i - n);
  return (
    <g className="mg-points">
      <path className="axis" d={`M0 ${p.at([0, 0])[1]}H${p.full}M${p.at([0, 0])[0]} 0V${p.full}`} />
      {all.flatMap((a) =>
        all.map((b) => {
          const [cx, cy] = p.at([a, b]);
          const yes = on([a, b]);
          return <circle key={`${a} ${b}`} cx={cx} cy={cy} r={yes ? 8 : 3} data-on={yes || undefined} />;
        }),
      )}
    </g>
  );
}

/** An arrow between two places of a drawing. */
export function Arrow({ from, to, kind = "hop-b" }: { from: readonly [number, number]; to: readonly [number, number]; kind?: string }) {
  const [dx, dy] = [to[0] - from[0], to[1] - from[1]];
  const l = Math.hypot(dx, dy);
  if (l < 1) return null;
  const [u, v] = [dx / l, dy / l];
  const wing = (s: number) => `${(to[0] - 13 * u + s * 7 * v).toFixed(1)} ${(to[1] - 13 * v - s * 7 * u).toFixed(1)}`;
  return <path className={`hop ${kind}`} d={`M${from.map((x) => x.toFixed(1)).join(" ")}L${to.map((x) => x.toFixed(1)).join(" ")}M${wing(1)}L${to.map((x) => x.toFixed(1)).join(" ")}L${wing(-1)}`} />;
}

/** A polynomial, the highest power first. */
export function Polynomial({ p, x }: { p: Poly; x: string }) {
  const c = trim(p);
  if (degree(c) < 0) return <>0</>;
  return (
    <span className="mg-poly">
      {c
        .map((v, i) => [v, i] as const)
        .filter(([v]) => v)
        .reverse()
        .map(([v, i], k) => (
          <Fragment key={i}>
            {k ? (v < 0 ? " − " : " + ") : v < 0 ? "−" : ""}
            {(Math.abs(v) !== 1 || !i) && Math.abs(v)}
            {i > 0 && <i>{x}</i>}
            {i > 1 && <sup>{i}</sup>}
          </Fragment>
        ))}
    </span>
  );
}

/** Numbers in rows, between two brackets. */
export function Table({ rows, label }: { rows: ReactNode[][]; label: string }) {
  return (
    <span className="mg-table" role="group" aria-label={label} style={{ gridTemplateColumns: `repeat(${rows[0].length}, auto)` }}>
      {rows.flatMap((r, i) => r.map((v, j) => <span key={`${i} ${j}`} style={{ gridArea: `${i + 1} / ${j + 1}` }}>{v}</span>))}
    </span>
  );
}
