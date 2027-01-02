"use client";

import { useMemo, useState } from "react";
import { Scrub } from "../kit";
import { count } from "./draw";
import { exchanged, factorial, gcd, reached, round, upTo, type Perm } from "./perm";
import "./rings.css";

const LETTERS = "ABCDEF";
/** Who sits on each chair, after everybody has moved on by one, or after two chairs have exchanged. */
const onward = (s: Perm): Perm => s.map((_, i) => s[(i + s.length - 1) % s.length]);

/**
 * People round a table, with two moves: two chairs exchange, or all move on. With `show=try` there are four chairs, and the
 * reader collects seatings. With `show=all` the number of chairs and the two that exchange are the reader's.
 */
export default function Chairs({ show = "try" }: { show?: "try" | "all" }) {
  const small = show === "try";
  const [{ n, a, b }, table] = useState(small ? { n: 4, a: 0, b: 2 } : { n: 6, a: 0, b: 3 });
  const [{ s, seen, moves }, sit] = useState({ s: upTo(n), seen: [upTo(n).join("")], moves: 0 });
  const all = useMemo(() => reached(upTo(n), [onward, (x) => exchanged(x, a, b)], (x) => x.join("")).length, [n, a, b]);
  const d = gcd(b - a, n);
  const begin = (n: number, a: number, b: number) => {
    table({ n, a, b });
    sit({ s: upTo(n), seen: [upTo(n).join("")], moves: 0 });
  };
  const go = (q: Perm) => sit({ s: q, seen: seen.includes(q.join("")) ? seen : [...seen, q.join("")], moves: moves + 1 });
  const seat = (i: number, r: number) => {
    const t = (2 * Math.PI * i) / n - Math.PI / 2;
    return [round(200 + r * Math.cos(t)), round(150 + r * Math.sin(t))];
  };
  /** People whose chairs differ by a multiple of d have one colour. */
  const colour = (x: number) => (d > 1 && !small ? ["spot", "spot spot--on", "spot spot--other"][x % d] : "spot");
  return (
    <>
      {!small && (
        <p>
          <Scrub value={n} min={3} max={6} px={26} label="How many chairs" on={(v) => begin(v, Math.min(a, v - 2), Math.max(Math.min(a, v - 2) + 1, Math.min(b, v - 1)))} /> chairs. The chairs{" "}
          <Scrub value={a + 1} min={1} max={b} px={26} label="The first chair that exchanges" on={(v) => begin(n, v - 1, b)} /> and <Scrub value={b + 1} min={a + 2} max={n} px={26} label="The second chair that exchanges" on={(v) => begin(n, a, v - 1)} /> exchange, or all move on.
        </p>
      )}
      <div className="duo">
        <svg viewBox="0 0 400 300" className="art art--square rings" role="img" aria-label={`On the chairs 1 to ${n} sit ${s.map((x) => LETTERS[x]).join(", ")}`}>
          <circle cx={200} cy={150} r={62} className="pway pway--pale" />
          <path className="pway pway--other" d={`M${seat(a, 80).join(" ")}L${seat(b, 80).join(" ")}`} />
          {s.map((x, i) => (
            <g key={i}>
              <g transform={`translate(${seat(i, 102).join(" ")})`}>
                <circle r={22} className={colour(x)} />
                <text y={7}>{LETTERS[x]}</text>
              </g>
              <text className="small" x={seat(i, 139)[0]} y={seat(i, 139)[1] + 6}>
                {i + 1}
              </text>
            </g>
          ))}
        </svg>
        <div>
          <p className="hands__acts" style={{ rowGap: 12 }}>
            <button type="button" className="btn btn--primary" onClick={() => go(exchanged(s, a, b))}>
              Chairs {a + 1} and {b + 1} exchange
            </button>
            <button type="button" className="btn btn--primary" onClick={() => go(onward(s))}>
              All move on
            </button>
            <button type="button" className="btn" onClick={() => begin(n, a, b)}>
              Begin again
            </button>
          </p>
          <div className="duo__say" aria-live="polite" style={{ "--say": small ? "8em" : "12em" } as React.CSSProperties}>
            <p className="big">
              {count(seen.length, "seating")} in {count(moves, "move")}.
            </p>
            {small ? (
              <>
                <p>{seen.map((x) => [...x].map((y) => LETTERS[+y]).join("")).join(", ")}</p>
                <p>{seen.length === all ? "These are all eight. Whatever you do now, you meet one of them again." : moves > 3 && moves > 2 * seen.length ? "You come to places where you have been. Mix the two moves." : "The letters stand in the order of the chairs 1, 2, 3, 4."}</p>
              </>
            ) : (
              <>
                <p>
                  These two moves reach {all === factorial(n) ? `all ${all}` : `${all} of the ${factorial(n)}`} seatings. The chairs that exchange are {b - a} apart, and {b - a} and {n} have the greatest common divisor {d}.
                </p>
                <p>
                  {d > 1
                    ? `The colours show the pattern that both moves keep: two people of one colour always sit ${d === 2 ? "an even number of chairs" : `a multiple of ${d} chairs`} apart.`
                    : b - a === 1
                      ? "They are neighbours, and one can sort."
                      : `In steps of ${b - a} one comes to all chairs, and on this way the two are neighbours.`}
                </p>
              </>
            )}
          </div>
        </div>
      </div>
    </>
  );
}
