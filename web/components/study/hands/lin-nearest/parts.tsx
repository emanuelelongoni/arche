import { Ratio } from "../lin-shared/parts";
import type { Q } from "../lin-shared/exact";
import { CX, CY, to, type P2 } from "../lin-shared/sheet";
import "./parts.css";

/** A vector whose coordinates may be fractions. */
export const Pair = ({ v }: { v: [Q, Q] }) => (
  <span className="triple">
    (<Ratio v={v[0]} />, <Ratio v={v[1]} />)
  </span>
);
/** The whole line of d, through 0 or through another point. */
export const Whole = ({ d, at = [0, 0], s, kind = "guide" }: { d: P2; at?: P2; s: number; kind?: string }) => {
  const far = 20 / (Math.hypot(...d) || 1);
  return <path className={kind} d={`M${to([at[0] - d[0] * far, at[1] - d[1] * far], s)}L${to([at[0] + d[0] * far, at[1] + d[1] * far], s)}`} />;
};
/** The name of a vector whose line is drawn: beside its end, and not on the line. */
export function Beside({ v, s, children }: { v: P2; s: number; children: string }) {
  const l = Math.hypot(...v);
  // Below the line, on the side to which it falls.
  const [x, y] = !l ? [0.7, -0.7] : v[0] < 0 || (v[0] === 0 && v[1] < 0) ? [-v[1] / l, v[0] / l] : [v[1] / l, -v[0] / l];
  return (
    <text x={CX + v[0] * s + x * 24} y={CY - v[1] * s - y * 24 + 7} className="cap">
      {children}
    </text>
  );
}
/** The small square at a right angle: at the point `at`, between the directions d and e. */
export function Right({ at, d, e, s }: { at: P2; d: P2; e: P2; s: number }) {
  const [l, m] = [Math.hypot(...d) * s, Math.hypot(...e) * s];
  if (l < 20 || m < 20) return null;
  const go = (a: number, b: number): P2 => [at[0] + (d[0] * a) / l + (e[0] * b) / m, at[1] + (d[1] * a) / l + (e[1] * b) / m];
  return <path className="right-angle" d={`M${to(go(13, 0), s)}L${to(go(13, 13), s)}L${to(go(0, 13), s)}`} />;
}
