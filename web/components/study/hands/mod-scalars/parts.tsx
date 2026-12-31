import { hours } from "./hours";
import "./mod-scalars.css";

const round = (v: number) => Math.round(v * 100) / 100;
/** Where the hour h of n stands on a circle, 0 at the top. */
export const around = (h: number, n: number, r: number) => [round(r * Math.sin((2 * Math.PI * h) / n)), round(-r * Math.cos((2 * Math.PI * h) / n))];

/** The points of a clock. `kind` gives the class of an hour, and hours that it names carry their number. */
export function Hours({ n, r, kind, size = 7, named = (h) => !!kind(h) }: { n: number; r: number; kind: (h: number) => string; size?: number; named?: (h: number) => boolean }) {
  return (
    <>
      <circle r={r} className="axis" fill="none" />
      {hours(n).map((h) => {
        const [x, y] = around(h, n, r);
        const [u, v] = around(h, n, r + size + 17);
        return (
          <g key={h}>
            <circle cx={x} cy={y} r={kind(h) ? size + 2 : size - 2} className={kind(h) || "hour"} />
            {named(h) && (
              <text x={u} y={v + 6}>
                {h}
              </text>
            )}
          </g>
        );
      })}
    </>
  );
}

/** Things in a sentence: a, b and c. */
export const and = (o: (string | number)[]) => (o.length < 2 ? `${o[0]}` : `${o.slice(0, -1).join(", ")} and ${o.at(-1)}`);
export const count = (n: number, one: string, many = `${one}s`) => `${n} ${n === 1 ? one : many}`;
