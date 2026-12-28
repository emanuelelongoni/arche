import type { Shape } from "./types";

const [W, H] = [26, 26];

/** A diagram of boxes. The boxes of `inside`, row by row, are filled, and the rest are outlines. */
export function Boxes({ x, y, shape, inside = shape, w = W, h = H }: { x: number; y: number; shape: Shape; inside?: Shape; w?: number; h?: number }) {
  return (
    <g transform={`translate(${x} ${y})`}>
      {shape.map((r, i) =>
        Array.from({ length: r }, (_, k) => <rect key={`${i},${k}`} x={k * w} y={i * h} width={w - 3} height={h - 3} rx={4} className={k < (inside[i] ?? 0) ? "bar" : "ab-box"} />),
      )}
    </g>
  );
}
