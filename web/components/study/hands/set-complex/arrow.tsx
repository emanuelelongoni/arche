/** An arrow in a drawing, from one point to another, with its tip at the end. Shorter than its tip it is not drawn. */
export function Arrow({ from, to, kind = "a", tip = 13, short = 0 }: { from: [number, number]; to: [number, number]; kind?: "a" | "b" | "thin"; tip?: number; short?: number }) {
  const l = Math.hypot(to[0] - from[0], to[1] - from[1]);
  if (l < 2) return null;
  const [u, v] = [(to[0] - from[0]) / l, (to[1] - from[1]) / l];
  const [x, y] = [to[0] - u * short, to[1] - v * short];
  const t = Math.min(tip, l * 0.6);
  const p = (n: number) => n.toFixed(1);
  const corner = (s: number) => `${p(x - u * t - s * v * t * 0.42)} ${p(y - v * t + s * u * t * 0.42)}`;
  return (
    <g className={`arr arr--${kind}`}>
      <path d={`M${p(from[0])} ${p(from[1])}L${p(x - u * t * 0.8)} ${p(y - v * t * 0.8)}`} />
      <path className="arr__tip" d={`M${p(x)} ${p(y)}L${corner(1)}L${corner(-1)}Z`} />
    </g>
  );
}
