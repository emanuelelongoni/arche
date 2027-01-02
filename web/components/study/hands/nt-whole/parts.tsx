import { signed } from "../kit";
import { Frac } from "../nt-division/parts";
import { upTo } from "../nt-division/whole";
import type { Q } from "./field";

/** A fraction with its sign. */
export const Rat = ({ v }: { v: Q }) => {
  const n = v.n < 0n ? -v.n : v.n;
  return (
    <span style={{ whiteSpace: "nowrap" }}>
      {v.n < 0n && "−"}
      {v.d === 1n ? String(n) : <Frac a={String(n)} b={String(v.d)} />}
    </span>
  );
};
/** x + y·unit, as one writes it: 3, −√5, 2 + 3i. */
export function plus(x: number, y: number, unit: string) {
  const tail = `${Math.abs(y) === 1 ? "" : Math.abs(y)}${unit}`;
  if (!y) return signed(x);
  if (!x) return (y < 0 ? "−" : "") + tail;
  return `${signed(x)} ${y < 0 ? "−" : "+"} ${tail}`;
}
/** √d, with i for √−1. */
export const root = (d: number) => (d === -1 ? "i" : `√${d < 0 ? `(${signed(d)})` : d}`);
export const to = (v: number) => Number(v.toFixed(1));

/** The points (x, y), |x| ≤ w and |y| ≤ h, of a square drawing of 460 with the origin in the middle, sx and sy to a step. */
export function Dots({ sx, sy = sx, w = Math.floor(222 / sx), h = Math.floor(222 / sy), on, r = 4 }: { sx: number; sy?: number; w?: number; h?: number; on: (x: number, y: number) => boolean | "more"; r?: number }) {
  return (
    <g>
      {upTo(2 * w + 1).flatMap((i) =>
        upTo(2 * h + 1).map((j) => {
          const [x, y] = [i - w, j - h];
          const o = on(x, y);
          return <circle key={`${x} ${y}`} cx={to(230 + x * sx)} cy={to(230 - y * sy)} r={o ? r + 1.6 : r * 0.6} className="nt-dot" data-on={o === "more" ? "more" : o || undefined} />;
        }),
      )}
    </g>
  );
}
export const Axes = () => <path className="axis" d="M8 230H452M230 8V452" />;
