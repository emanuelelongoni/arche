import { primesTo } from "./numbers";
import "./line.css";

export const PRIMES = primesTo(23);
export const X = (i: number) => 74 + i * 56;
export const WIDTH = 580;

/** The points of a ring that are points of ℤ: a pin for each prime number, and the long bar for {0}, which all others touch. */
export function Line({ y, has, bar, name, kind = "rs-on" }: { y: number; has: (p: number) => boolean; bar: boolean; name?: string; kind?: string }) {
  return (
    <g>
      <path className={`rs-bar${bar ? "" : " rs-bar--off"}`} d={`M46 ${y}H${WIDTH - 24}`} />
      {PRIMES.map((p, i) => (
        <circle key={p} cx={X(i)} cy={y} r={9} className={has(p) ? kind : "rs-off"} />
      ))}
      {name && (
        <text data-start x={40} y={y - 24}>
          {name}
        </text>
      )}
    </g>
  );
}
export const Names = ({ y }: { y: number }) => (
  <>
    {PRIMES.map((p, i) => (
      <text key={p} x={X(i)} y={y} className="rs-name">
        {p}
      </text>
    ))}
  </>
);
