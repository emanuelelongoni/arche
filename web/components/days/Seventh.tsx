"use client";

import { Libre_Caslon_Display, Libre_Caslon_Text } from "next/font/google";
import { useEffect, useRef, useState, type KeyboardEvent, type PointerEvent } from "react";
import { Stage, type PostProps } from "./Stage";

const display = Libre_Caslon_Display({ weight: "400", subsets: ["latin"], variable: "--day-display", preload: false });
const text = Libre_Caslon_Text({ weight: "400", subsets: ["latin"], variable: "--day-text", preload: false });

type P = [number, number];
const on = (p: P, q: P, t: number): P => [p[0] + (q[0] - p[0]) * t, p[1] + (q[1] - p[1]) * t];
const mean = (A: P, B: P, C: P, a: number, b: number, c: number): P => [(a * A[0] + b * B[0] + c * C[0]) / (a + b + c), (a * A[1] + b * B[1] + c * C[1]) / (a + b + c)];
const area = (p: P, q: P, r: P) => Math.abs((q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0])) / 2;
const path = (...ps: P[]) => `M${ps.map((p) => p.map((v) => v.toFixed(1)).join(" ")).join("L")}Z`;
const mid = (...ps: P[]): P => [ps.reduce((s, p) => s + p[0], 0) / ps.length, ps.reduce((s, p) => s + p[1], 0) / ps.length];

export default function Seventh({ post }: PostProps) {
  const svg = useRef<SVGSVGElement>(null);
  const [box, setBox] = useState<P>([1440, 700]);
  // Corners as parts of the width and the height.
  const [at, setAt] = useState<P[]>([[0.55, 0.9], [0.95, 0.76], [0.72, 0.07]]);
  const [narrow, setNarrow] = useState(false);
  const [cut, setCut] = useState(false);
  const [held, setHeld] = useState<{ corner: number; pointer: number } | null>(null);
  // The same question that the style sheet asks before it puts the words over the picture.
  useEffect(() => {
    const asks = matchMedia("(max-width: 820px)");
    const look = () => setNarrow(asks.matches);
    look();
    asks.addEventListener("change", look);
    return () => asks.removeEventListener("change", look);
  }, []);
  useEffect(() => {
    let first = true;
    const watch = new ResizeObserver(([e]) => {
      const { width, height } = e.contentRect;
      if (!width) return;
      setBox([width, height]);
      if (first && matchMedia("(max-width: 820px)").matches) setAt([[0.08, 0.9], [0.93, 0.8], [0.42, 0.07]]);
      first = false;
    });
    watch.observe(svg.current!);
    return () => watch.disconnect();
  }, []);
  // On a wide screen the words stand on the left, and no corner may go behind them.
  const least = narrow ? 0.015 : 510 / box[0];
  const inside = (p: P): P => [Math.min(0.985, Math.max(least, p[0])), Math.min(0.97, Math.max(0.03, p[1]))];
  const seen = at.map(inside);
  const [A, B, C] = seen.map((p): P => [p[0] * box[0], p[1] * box[1]]);
  const [D, E, F] = [on(B, C, 1 / 3), on(C, A, 1 / 3), on(A, B, 1 / 3)];
  // Where the lines meet, as balance points of masses in the corners.
  const [X, Y, Z] = [mean(A, B, C, 1, 4, 2), mean(A, B, C, 2, 1, 4), mean(A, B, C, 4, 2, 1)];
  const put = (i: number, p: P) => {
    setAt(at.map((q, j): P => (j === i ? inside(p) : q)));
  };
  const drag = (e: PointerEvent) => {
    if (held?.pointer !== e.pointerId) return;
    const r = svg.current!.getBoundingClientRect();
    put(held.corner, [(e.clientX - r.left) / r.width, (e.clientY - r.top) / r.height]);
  };
  const drop = (e: PointerEvent) => held?.pointer === e.pointerId && setHeld(null);
  const key = (i: number) => (e: KeyboardEvent) => {
    const by = { ArrowLeft: [-1, 0], ArrowRight: [1, 0], ArrowUp: [0, -1], ArrowDown: [0, 1] }[e.key];
    if (!by) return;
    e.preventDefault();
    put(i, [seen[i][0] + by[0] * 0.015, seen[i][1] + by[1] * 0.025]);
  };
  const pieces: [P, P, P][] = [[A, Z, B], [Z, X, B], [B, X, C], [X, Y, C], [C, Y, A], [Y, Z, A], [X, Y, Z]];
  const labels = pieces.map((p) => mid(...p));
  const font = Math.max(15, Math.min(40, Math.sqrt(area(A, B, C)) / 16));
  // Too thin or too small, if the numbers of the pieces would lie on one another.
  const flat = area(A, B, C) < 0.02 * box[0] * box[1] || labels.some((p, i) => labels.slice(0, i).some((q) => Math.hypot(p[0] - q[0], p[1] - q[1]) < 1.2 * font));
  return (
    <Stage
      post={post}
      className={`${display.variable} ${text.variable}`}
      art={
        <svg ref={svg} viewBox={`0 0 ${box[0]} ${box[1]}`} role="group" aria-label={flat ? "A triangle too thin or too small to show its pieces." : "A triangle with a line from each corner to a point one third along the opposite side. The lines leave a small black triangle in the middle."} onPointerMove={drag} onPointerUp={drop} onPointerCancel={drop}>
          <path d={path(A, B, X)} fill="#0E638E" />
          <path d={path(B, C, Y)} fill="#D42A20" />
          <path d={path(C, A, Z)} fill="#FAC22B" />
          <path d={path(X, Y, Z)} fill="#111" />
          <g stroke="#F7F1E1" strokeWidth="3" fill="none">
            <path d={`M${A}L${D}M${B}L${E}M${C}L${F}`} />
          </g>
          {cut && <path className="seventh__cut" d={`M${B}L${Z}M${C}L${X}M${A}L${Y}`} stroke="#111" strokeWidth="2" strokeDasharray="7 6" fill="none" />}
          {cut &&
            !flat &&
            labels.map((c, i) => (
              <text key={i} x={c[0]} y={c[1]} dy=".34em" textAnchor="middle" fontSize={font} fill={i === 4 || i === 5 ? "#111" : "#F7F1E1"}>
                {i + 1}
              </text>
            ))}
          {[A, B, C].map((p, i) => (
            <g key={i} className="seventh__corner" tabIndex={0} role="button" aria-label={`Corner ${i + 1}. Drag it, or move it with the arrow keys.`} transform={`translate(${p[0]} ${p[1]})`} onKeyDown={key(i)} onPointerDown={(e) => {
                e.preventDefault();
                if (held) return;
                svg.current!.setPointerCapture(e.pointerId);
                setHeld({ corner: i, pointer: e.pointerId });
              }}>
              <circle r="26" fill="transparent" />
              <circle r="9" fill="#F7F1E1" stroke="#111" strokeWidth="3" />
            </g>
          ))}
        </svg>
      }
    >
      <p className="stage__told" role="status">
        {cut && flat ? "The triangle is too thin or too small to show the pieces. Spread the corners apart." : cut ? "Seven pieces of the same area. A dashed line ends in the middle of a side, so it halves its triangle. And the half that touches the black one has a side as long on the same line, and the same corner opposite." : ""}
      </p>
      <div className="stage__acts">
        <button type="button" aria-pressed={cut} onClick={() => setCut(!cut)}>
          {cut ? "Without the cuts" : "Cut it up"}
        </button>
      </div>
    </Stage>
  );
}
