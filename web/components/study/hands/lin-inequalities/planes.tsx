import { clip, type Row } from "./rows";
import "./inequalities.css";

const n1 = (x: number) => +x.toFixed(1);
/** The square of the drawing, from −M to M in both directions. */
export const M = 7;
export const X = (v: number) => n1(170 + (v * 160) / M);
export const Y = (v: number) => n1(170 - (v * 160) / M);
const BOX: [number, number][] = [[-M, -M], [M, -M], [M, M], [-M, M]];
const path = (p: [number, number][]) => (p.length > 2 ? "M" + p.map(([x, y]) => `${X(x)} ${Y(y)}`).join("L") + "Z" : "");

/** The border line of an inequality inside the square, if it has one. */
function border({ a, b }: Row) {
  const l = Math.hypot(a[0], a[1]);
  if (!l) return "";
  const [cx, cy] = [(a[0] * b) / (l * l), (a[1] * b) / (l * l)];
  const [dx, dy] = [(-a[1] / l) * 60, (a[0] / l) * 60];
  return `M${X(cx - dx)} ${Y(cy - dy)}L${X(cx + dx)} ${Y(cy + dy)}`;
}

/** Half planes in one square: each inequality shades what it allows, and what all allow is dark. */
export function Planes({ rows, sum, point, label }: { rows: Row[]; sum?: Row; point?: [number, number]; label: string }) {
  const all = rows.reduce<[number, number][]>((p, r) => clip(p, r), BOX);
  const shows = point && Math.abs(point[0]) <= M && Math.abs(point[1]) <= M;
  return (
    <svg viewBox="0 0 340 340" className="art art--square halves" role="img" aria-label={label}>
      <svg x="10" y="10" width="320" height="320" viewBox="10 10 320 320">
        {rows.map((r, i) => (
          <path key={i} className="halves__one" d={path(clip(BOX, r))} />
        ))}
        <path className="halves__all" d={path(all)} />
        <path className="axis" d={`M10 170H330M170 10V330`} />
        {rows.map((r, i) => (
          <path key={i} className="halves__edge" d={border(r)} />
        ))}
        {sum && <path className="halves__sum" d={border(sum)} />}
        {shows && <circle className="dot-b" cx={X(point[0])} cy={Y(point[1])} r={7} />}
      </svg>
    </svg>
  );
}
