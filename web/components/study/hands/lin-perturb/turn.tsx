"use client";

import { useRef } from "react";
import { Choose, Grip, Mixed, Scrub, kept } from "../kit";
import { clamp, dec } from "../numbers";
import "./sums.css";

type Pair = [number, number];
/** The eigenvalues of A and of B, and the angle in degrees between their eigenvectors for the larger one. */
const own = kept<{ a: Pair; b: Pair; turn: number }>({ a: [3, 1], b: [1, -1], turn: 30 });
const n1 = (x: number) => +x.toFixed(1);
const say = (x: number) => (Math.abs(x * 2 - Math.round(x * 2)) < 1e-9 ? <Mixed v={Math.round(x * 2) / 2} /> : <>{dec(x)}</>);

/** Two symmetric matrices of size two, and what their sum can be when one is turned against the other. */
export default function Turn() {
  const { a, b, turn } = own.use();
  const svg = useRef<SVGSVGElement>(null);
  const [p, q] = [(a[0] - a[1]) / 2, (b[0] - b[1]) / 2];
  const t = (turn * Math.PI) / 90;
  const [x, y] = [p + q * Math.cos(t), q * Math.sin(t)];
  const m = (a[0] + a[1] + b[0] + b[1]) / 2;
  const r = Math.hypot(x, y);
  const s = Math.min(410 / Math.max(2 * q, p + q, 0.1), 145 / Math.max(q, 0.1), 90);
  const [ox, oy] = [230 - (s * (Math.min(0, p - q) + p + q)) / 2, 160];
  const at = (u: number, v: number): Pair => [n1(ox + u * s), n1(oy - v * s)];
  const [tx, ty] = at(x, y);
  const [px, py] = at(p, 0);
  const X = (v: number) => n1(230 + v * 28);
  const change = (key: "a" | "b", k: 0 | 1) => (v: number) => {
    const now = own.now()[key];
    const next: Pair = k ? [Math.max(now[0], v), v] : [v, Math.min(now[1], v)];
    own.set({ [key]: next });
  };
  const num = (key: "a" | "b", k: 0 | 1) => <Scrub value={own.now()[key][k]} min={key === "a" ? -4 : -3} max={key === "a" ? 4 : 3} px={18} label={`${k ? "Smaller" : "Larger"} eigenvalue of ${key.toUpperCase()}`} on={change(key, k)} />;
  const rows = [0, 1].map((k) => ({ from: a[k] + b[1], to: a[k] + b[0], now: m + (k ? -r : r), old: a[k] }));
  return (
    <div className="push">
      <p>
        <i>A</i> has the eigenvalues {num("a", 0)} and {num("a", 1)}, and <i>B</i> has {num("b", 0)} and {num("b", 1)}. Turn the eigenvectors of <i>B</i> against those of <i>A</i>.
      </p>
      <Choose names={["the same directions", "by 30°", "by 45°", "by 90°"]} at={[0, 30, 45, 90].indexOf(turn)} on={(i) => own.set({ turn: [0, 30, 45, 90][i] })} label="The angle between the eigenvectors" />
      <div className="duo duo--even">
        <svg ref={svg} viewBox="0 0 460 320" className="art art--square" role="group" aria-label={`The arrows of A and of B make a triangle. The third side has the length ${dec(r)}`}>
          {q > 0 && <circle className="push__orbit" cx={px} cy={py} r={n1(q * s)} />}
          <path className="hop hop-a" d={`M${at(0, 0).join(" ")}L${px} ${py}`} />
          <path className="hop hop-b" d={`M${px} ${py}L${tx} ${ty}`} />
          <path className="push__sum" d={`M${at(0, 0).join(" ")}L${tx} ${ty}`} />
          <circle className="dot-a" cx={at(0, 0)[0]} cy={at(0, 0)[1]} r={4} />
          {q > 0 && (
            <Grip
              svg={svg}
              x={tx}
              y={ty}
              now={turn}
              min={0}
              max={180}
              says={`Turned by ${turn} degrees`}
              kind="b"
              label="The tip of the arrow of B"
              move={(u, v) => own.set({ turn: ((Math.round((Math.atan2(py - v, u - px) * 90) / Math.PI) % 180) + 180) % 180 })}
              nudge={(d) => own.set({ turn: clamp(turn + d * 5, 0, 180) })}
            />
          )}
        </svg>
        <svg viewBox="0 0 460 320" className="art art--square" role="img" aria-label="The eigenvalues of A, the segments in which those of the sum must lie, and where they are">
          {rows.map((w, k) => (
            <g key={k} transform={`translate(0 ${k ? 215 : 85})`}>
              <path className="axis" d="M20 0H440" />
              <rect className="push__room" x={X(w.from) - 4} y={-15} width={X(w.to) - X(w.from) + 8} height={30} rx={15} />
              <path className="push__faint" d={`M${X(w.old)} -32V0`} />
              <circle className="dot-a" cx={X(w.old)} cy={-32} r={6} />
              <circle cx={X(w.now)} cy={0} r={9} fill="var(--ink)" />
              <text x={X(w.old)} y={-44}>
                {`${k ? "smaller" : "larger"} one of A`}
              </text>
              <text x={X(w.now)} y={38}>
                {"of A + B"}
              </text>
            </g>
          ))}
        </svg>
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6em" } as React.CSSProperties}>
        <p className="big">
          <i>A</i> + <i>B</i> has the eigenvalues {say(m + r)} and {say(m - r)}.
        </p>
        <p>
          {q === 0 ? (
            <>
              <i>B</i> is a multiple of the identity. It has no direction, and both eigenvalues of <i>A</i> move by {say(b[0])}.
            </>
          ) : p === 0 ? (
            <>
              <i>A</i> is a multiple of the identity. So turning changes nothing: the eigenvalues of <i>B</i> are moved by {say(a[0])}.
            </>
          ) : (
            <>
              The larger one must lie between {say(rows[0].from)} and {say(rows[0].to)}, the smaller one between {say(rows[1].from)} and {say(rows[1].to)}. {turn % 180 === 0 ? "In the same directions, larger adds to larger and smaller to smaller." : turn === 90 ? "At a right angle, larger meets smaller." : "Their sum never changes."}
            </>
          )}
        </p>
      </div>
    </div>
  );
}
