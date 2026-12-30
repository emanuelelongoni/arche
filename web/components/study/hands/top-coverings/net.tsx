import type { Shuffle } from "./shuffles.ts";

/** Knots with the wires of two loops a and b between them. */
export function Net({ at: raw, a, b, names, r = 15, on }: { at: [number, number][]; a: Shuffle; b: Shuffle; names: string[]; r?: number; on?: number }) {
  const round = (v: number) => Math.round(v * 10) / 10;
  const at = raw.map(([x, y]) => [round(x), round(y)]);
  const mid = at.reduce(([x, y], [u, v]) => [x + u / at.length, y + v / at.length], [0, 0]);
  const wire = (g: Shuffle, side: number) =>
    g.map((j, i) => {
      const [p, q] = [at[i], at[j]];
      if (i === j) {
        // a ring at the knot, away from the middle, a on the one side and b on the other
        const out = Math.atan2(p[1] - mid[1], p[0] - mid[0] || 0.001) + side * 0.62;
        const [u, v] = [p[0] + 88 * Math.cos(out - 0.5), p[1] + 88 * Math.sin(out - 0.5)];
        const [s, t] = [p[0] + 88 * Math.cos(out + 0.5), p[1] + 88 * Math.sin(out + 0.5)];
        return `M${p.join(" ")}C${[u, v, s, t].map(round).join(" ")} ${p.join(" ")}`;
      }
      const [dx, dy] = [q[0] - p[0], q[1] - p[1]];
      const lift = side > 0 ? 0.13 : 0.27;
      return `M${p.join(" ")}Q${round((p[0] + q[0]) / 2 - dy * lift)} ${round((p[1] + q[1]) / 2 + dx * lift)} ${q.join(" ")}`;
    });
  return (
    <>
      {wire(a, 1).map((d, i) => (
        <path key={`a${i}`} className="a" d={d} />
      ))}
      {wire(b, -1).map((d, i) => (
        <path key={`b${i}`} className="b" d={d} />
      ))}
      {at.map(([x, y], i) => (
        <g key={i}>
          <circle className={i === on ? "mine" : "open"} cx={x} cy={y} r={r} />
          <text className={i === on ? "on" : undefined} x={x} y={y + 5} textAnchor="middle">
            {names[i]}
          </text>
        </g>
      ))}
    </>
  );
}
