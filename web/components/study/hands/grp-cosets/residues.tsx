"use client";

import type { CSSProperties } from "react";
import { Scrub, kept, signed } from "../kit";
import { mod, upTo } from "./groups";
import { gcd, lcm, solve } from "./whole";
import "./residues.css";

/** Two moduli m and n, and an integer x. */
const own = kept<{ mine: { m: number; n: number; x: number } | null; cell: [number, number] | null }>({ mine: null, cell: null });

/** Steps of a wheel with m teeth: the marked tooth is at the top at the beginning, and goes round clockwise. */
function Wheel({ m, x, name }: { m: number; x: number; name: string }) {
  const tooth = (i: number, r: number) => `${(r * Math.sin((2 * Math.PI * i) / m)).toFixed(2)} ${(-r * Math.cos((2 * Math.PI * i) / m)).toFixed(2)}`;
  return (
    <svg viewBox="-60 -66 120 132" role="img" aria-label={`${name}: ${m} teeth, the marked one is ${x} steps from the top`}>
      <circle r={36} className="wheels__disc" />
      {upTo(m).map((i) => (
        <path key={i} d={`M${tooth(i, 36)}L${tooth(i, 50)}`} className="wheels__tooth" data-mark={i === x || undefined} />
      ))}
      <path d="M0-62l-4-4h8z" className="wheels__top" />
      <text y={7} textAnchor="middle">
        {x}
      </text>
    </svg>
  );
}

/** Two questions about an integer: its remainders modulo m and modulo n. A table has a place for each pair of answers. The reader takes m, n and x (`answers`), turns two wheels (`wheels`), or asks for given remainders (`solve`). */
export default function Residues({ show = "answers", m: m0 = 4, n: n0 = 6, x: x0 = 9 }: { show?: "answers" | "wheels" | "solve"; m?: number; n?: number; x?: number }) {
  const { mine, cell } = own.use();
  const { m, n, x } = mine ?? { m: m0, n: n0, x: x0 };
  const put = (c: Partial<{ m: number; n: number; x: number }>) => own.set({ mine: { m, n, x, ...c }, cell: null });
  const [g, l] = [gcd(m, n), lcm(m, n)];
  const [a, b] = cell ?? [mod(x, m), mod(x, n)];
  const found = solve(m, n, a, b);
  const seen = (y: number) => (show === "wheels" ? y <= x : true);
  const [u, v] = [solve(m, n, 1 % m, 0), solve(m, n, 0, 1 % n)];
  const from = <b className="cnum">{signed(x)}</b>;
  return (
    <>
      <p className="residues__given">
        {show === "wheels" ? "Teeth of the two wheels: " : "Remainders modulo "}
        <Scrub value={m} min={2} max={9} label="The first modulus" on={(m) => put({ m, x: show === "wheels" ? 0 : x })} /> and {show === "wheels" ? "" : "modulo "}
        <Scrub value={n} min={2} max={9} label="The second modulus" on={(n) => put({ n, x: show === "wheels" ? 0 : x })} />
        {show === "answers" && (
          <>
            {" "}
            of the integer <Scrub value={x} min={-99} max={99} px={6} label="The integer" on={(x) => put({ x })} />
          </>
        )}
      </p>
      <div className="duo">
        <div className="residues" role="group" aria-label="A place for each pair of remainders" style={{ "--n": n } as CSSProperties}>
          <i />
          {upTo(n).map((j) => (
            <i key={j} data-now={j === b || undefined}>
              {j}
            </i>
          ))}
          {upTo(m).map((i) => [
            <i key={`r${i}`} data-now={i === a || undefined}>
              {i}
            </i>,
            ...upTo(n).map((j) => {
              const y = solve(m, n, i, j);
              const here = i === a && j === b;
              return show === "wheels" ? (
                <span key={`${i},${j}`} data-in={(y !== undefined && seen(y)) || undefined} data-here={here || undefined}>
                  {y !== undefined && seen(y) ? y : ""}
                </span>
              ) : (
                <button key={`${i},${j}`} type="button" data-in={y !== undefined || undefined} data-here={here || undefined} aria-label={`The remainders ${i} and ${j}`} onClick={() => (y === undefined ? own.set({ mine: { m, n, x }, cell: [i, j] }) : put({ x: y }))}>
                  {y ?? ""}
                </button>
              );
            }),
          ])}
        </div>
        <div>
          {show === "wheels" && (
            <>
              <div className="wheels">
                <Wheel m={m} x={mod(x, m)} name="The first wheel" />
                <Wheel m={n} x={mod(x, n)} name="The second wheel" />
              </div>
              <p className="hands__acts">
                <button type="button" className="btn btn--primary" onClick={() => put({ x: x + 1 })} disabled={x >= l}>
                  One step
                </button>
                <button type="button" className="btn" onClick={() => put({ x: x >= l ? 0 : l })}>
                  {x >= l ? "Back to the beginning" : "Turn until both marks are on top"}
                </button>
              </p>
            </>
          )}
          <div className="duo__say" aria-live="polite" style={{ "--say": show === "wheels" ? "8.5em" : "12.5em" } as CSSProperties}>
            {show === "wheels" ? (
              <>
                <p className="big">{x === 0 ? "Both marks are on top." : x < l ? `After ${x === 1 ? "one step" : `${x} steps`}: ${a} and ${b}.` : `After ${l} steps both marks are on top again.`}</p>
                <p>
                  {x < l
                    ? `Seen so far: ${x + 1} of the ${m * n} positions.`
                    : l === m * n
                      ? `All ${m * n} positions have been seen, and none came twice on the way.`
                      : `Only ${l} of the ${m * n} positions have been seen, since ${g} divides both ${m} and ${n}. The others will not come any more.`}
                </p>
              </>
            ) : found === undefined ? (
              <>
                <p className="big">
                  No integer leaves {a} and {b}.
                </p>
                <p>
                  Both {m} and {n} are divisible by {g}. So such an integer would leave {a % g} modulo {g} because of the first remainder, and {b % g} because of the second.
                </p>
              </>
            ) : show === "answers" ? (
              <>
                <p className="big">
                  {from} leaves {a} and {b}.
                </p>
                <p>
                  Whoever knows only the two remainders knows that the number is one of …, {signed(found - l)}, {found}, {found + l}, … So they know it modulo {l}.
                </p>
                <p>
                  {g === 1 ? `All ${m * n} pairs occur. Neither remainder says anything about the other.` : `${l} of the ${m * n} pairs occur. Each remainder already tells what the number is modulo ${g}, so this is said twice.`}
                </p>
              </>
            ) : (
              <>
                <p className="big">
                  {found} leaves {a} and {b}.
                </p>
                {g === 1 ? (
                  <p>
                    The number {u} leaves 1 and 0, and {v} leaves 0 and 1. So {a} · {u} + {b} · {v} = {a * u! + b * v!} leaves {a} and {b}{a * u! + b * v! === found ? "." : `, and modulo ${l} it is ${found}.`}
                  </p>
                ) : (
                  <p>
                    It can be done here, because {a} and {b} {a === b ? "are equal." : `differ by a multiple of ${g}.`} But no number leaves 1 and 0, so one cannot put the answer together from two simple ones.
                  </p>
                )}
                <p>All other solutions differ from it by multiples of {l}.</p>
              </>
            )}
          </div>
        </div>
      </div>
    </>
  );
}
