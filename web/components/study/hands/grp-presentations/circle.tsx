"use client";

import { useState } from "react";
import { doublings, leastPrime } from "./groups";
import "./presentations.css";

const PRIMES = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47];
const NAMES = ["a", "d", "c", "b"];
const SPOT = [[230, 60], [90, 60], [90, 190], [230, 190]];
const divisors = (n: number) => Array.from({ length: n }, (_, i) => i + 1).filter((d) => n % d === 0 && d > 1 && leastPrime(d) === d);

/** The reader chooses a prime for b, and walks back round the circle while the primes fall. */
export default function Circle() {
  const [chain, setChain] = useState<number[]>([]);
  const p = chain[chain.length - 1];
  const ring = p > 2 ? doublings(p) : [];
  const r = ring.length;
  const who = NAMES[(chain.length + 2) % 4];
  const before = NAMES[(chain.length + 3) % 4];
  const spot = (i: number) => SPOT[(i + 3) % 4];
  const at = (i: number): [number, number] => [470 + 100 * Math.sin((2 * Math.PI * i) / r), 125 - 100 * Math.cos((2 * Math.PI * i) / r)];
  return (
    <>
      <p>
        {chain.length ? (
          <>
            {p > 2 ? <>Go on, against the arrows, to a prime divisor of the order of <i>{before}</i>.</> : "You have gone against the arrows."}
          </>
        ) : (
          <>
            Suppose that <i>b</i> is not <i>e</i>. Choose a prime divisor of its order.
          </>
        )}
      </p>
      <svg viewBox="0 0 640 250" className="art rules" role="img" aria-label={`The circle of a, b, c, d${p > 2 ? `, and the powers of 2 modulo ${p}: ${ring.join(", ")}` : ""}`}>
        <path className="thin" d="M230 88V162M202 190H118M90 162V88M118 60H202" />
        {[[230, 160, "l-6 -11h12z"], [120, 190, "l11 -6v12z"], [90, 90, "l-6 11h12z"], [200, 60, "l-11 -6v12z"]].map(([x, y, d]) => (
          <path key={`${x}${y}`} className="dot dot--pale" d={`M${x} ${y}${d}`} />
        ))}
        {SPOT.map(([x, y], i) => (
          <g key={i}>
            <circle className="dot dot--open" cx={x} cy={y} r="24" />
            <text x={x} y={y + 6} textAnchor="middle" fontStyle="italic">{NAMES[i]}</text>
          </g>
        ))}
        {chain.slice(-4).map((q, j, last) => {
          const [x, y] = spot(chain.length - last.length + j);
          return <text key={j} x={x + (x > 160 ? 36 : -36)} y={y + 6} textAnchor={x > 160 ? "start" : "end"} fontWeight={j === last.length - 1 ? 700 : 400}>{q}</text>;
        })}
        {ring.map((v, i) => {
          const [x, y] = at(i + 1);
          return (
            <g key={v}>
              <circle className={v === 1 ? "dot dot--b" : "dot"} cx={x} cy={y} r={r > 24 ? 3 : 4.5} />
              {r <= 24 && <text x={470 + (x - 470) * 1.17} y={131 + (y - 125) * 1.17} textAnchor="middle">{v}</text>}
            </g>
          );
        })}
        {r > 0 && <text x={470} y={131} textAnchor="middle">modulo {p}</text>}
      </svg>
      <div className="choose">
        {(chain.length ? (p > 2 ? divisors(r) : []) : PRIMES).map((q) => (
          <button key={q} type="button" onClick={() => setChain([...chain, q])}>
            {q}
          </button>
        ))}
        {chain.length > 0 && (
          <button type="button" onClick={() => setChain([])}>
            Begin again
          </button>
        )}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "10em" } as React.CSSProperties}>
        {!chain.length ? (
          <p>An odd number is needed, for the order of <i>b</i> divides a number 2<sup>k</sup> − 1.</p>
        ) : p > 2 ? (
          <p>
            Modulo {p} the powers of 2 come back to 1 after {r} steps. So the order of <i>{before}</i> is divisible by {r}. {divisors(r).length > 1 ? `The prime divisors of ${r} are ${divisors(r).slice(0, -1).join(", ")} and ${divisors(r)[divisors(r).length - 1]}, all smaller than ${p}. Choose any of them.` : `The only prime divisor of ${r} is ${divisors(r)[0]}, and it is smaller than ${p}.`}
          </p>
        ) : (
          <>
            <p className="big">Here the walk ends.</p>
            <p>
              The order of <i>{who}</i> would be even. But <i>{before}</i> squares <i>{who}</i> by conjugation, so the order of <i>{who}</i> divides a number 2<sup>k</sup> − 1 and is odd. You came as far as {chain.join(", ")}. The circle would demand that the walk never ends.
            </p>
          </>
        )}
      </div>
    </>
  );
}
