import { height, withNorm, type Num, type Ring } from "./ring";
import "./grid.css";

const [W, H] = [460, 420];
/** The numbers of the ring as points. With a root a, the large points are the ideal of p and a + θ. The circle goes through all points of the norm p. */
export function Ideal({ r, p, a }: { r: Ring; p: number; a: number | null }) {
  const R = Math.sqrt(p) * 1.55 + 0.6;
  const S = H / 2 / R;
  const h = height(r);
  const at = ([x, y]: Num) => [W / 2 + (x + (r.t * y) / 2) * S, H / 2 - y * h * S] as const;
  const all: Num[] = [];
  const Y = Math.floor(R / h);
  const X = Math.ceil((W / H) * R + Y / 2) + 1;
  for (let y = -Y; y <= Y; y++) for (let x = -X; x <= X; x++) if (Math.abs(x + (r.t * y) / 2) < (W / H) * R) all.push([x, y]);
  const inIt = ([x, y]: Num) => a !== null && (x - a * y) % p === 0;
  const on = withNorm(r, p);
  const dot = (z: Num, s: number) => {
    const [x, y] = at(z);
    return `M${(x - s).toFixed(1)} ${y.toFixed(1)}a${s} ${s} 0 1 0 ${2 * s} 0a${s} ${s} 0 1 0 ${-2 * s} 0`;
  };
  return (
    <svg viewBox={`0 0 ${W} ${H}`} className="art art--square" role="img" aria-label={`The numbers of the ring, and the circle of the norm ${p}, which ${on.length ? `goes through ${on.length} of them` : "goes through none of them"}`}>
      <path className="rq-dot" d={all.filter((z) => !inIt(z)).map((z) => dot(z, Math.min(3, S / 5))).join("")} />
      <circle cx={W / 2} cy={H / 2} r={Math.sqrt(p) * S} className="rq-far" />
      <path className="rq-on" d={all.filter(inIt).map((z) => dot(z, 5.5)).join("")} />
      {on.map((z) => {
        const [x, y] = at(z);
        return <circle key={z.join()} cx={x.toFixed(1)} cy={y.toFixed(1)} r={9} className="rq-far" />;
      })}
      <text x={W / 2 + 13} y={H / 2 + 20} className="num--pale">
        0
      </text>
    </svg>
  );
}
