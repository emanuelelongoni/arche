"use client";

import { Scrub, kept } from "../kit";
import { gcd, upTo } from "./groups";
import { cell, lcm, pieces } from "./integers";
import { Places } from "./rows";
import { and, count, sup } from "./said";
import "./own-pieces.css";

const own = kept({ n: 30 });
const table = kept({ m: 3, n: 5, k: 1 });
const point = (t: number, r: number) => `${(210 + r * Math.sin(2 * Math.PI * t)).toFixed(2)} ${(210 - r * Math.cos(2 * Math.PI * t)).toFixed(2)}`;

/** One turn after the other, as arcs with a head, each a little further out. */
function Turns({ n, steps }: { n: number; steps: number[] }) {
  let from = 0;
  const arcs = steps.map((s, i) => {
    const [a, b] = [from / n, (from + s) / n];
    from += s;
    const r = (t: number) => 84 + 24 * i + 14 * ((t - a) / (b - a));
    const line = upTo(61).map((j) => a + ((b - a) * j) / 60).map((t) => point(t, r(t)));
    const head = 9 / (2 * Math.PI * r(b));
    return `M${line.join("L")}M${point(b - head, r(b) - 9)}L${line.at(-1)}L${point(b - head, r(b) + 9)}`;
  });
  return (
    <svg viewBox="0 0 420 420" className="art art--square turns" role="img" aria-label={`Turns by ${steps.map((s) => `${s}/${n}`).join(", ")}, one after the other`}>
      <circle cx={210} cy={210} r={194} className="turns__ring" />
      <g className="turns__tick">
        {upTo(n).map((k) => (
          <path key={k} d={`M${point(k / n, 188)}L${point(k / n, 200)}`} />
        ))}
      </g>
      <g>
        {arcs.map((d, i) => (
          <path key={i} d={d} className="turns__arc" />
        ))}
      </g>
      <circle cx={point(1 / n, 194).split(" ")[0]} cy={point(1 / n, 194).split(" ")[1]} r={7} className="turns__end" />
    </svg>
  );
}

function Pieces() {
  const { n } = own.use();
  const all = pieces(n);
  const s = all.reduce((t, p) => t + p.e, 0);
  const g = (e: number) => (e === 1 ? "g" : `g${sup(e)}`);
  return (
    <>
      <p>
        Let <i>g</i> be one <Scrub value={n} min={2} max={90} label="The order of g" on={(v) => own.set({ n: v })} />
        {n === 2 ? "nd" : n % 10 === 1 && n !== 11 ? "st" : n % 10 === 2 && n !== 12 ? "nd" : n % 10 === 3 && n !== 13 ? "rd" : "th"} of a turn. So <i>g</i> has order {n}.
      </p>
      <div className="duo">
        <Turns n={n} steps={all.map((p) => p.e)} />
        <div className="duo__say" aria-live="polite" style={{ "--say": "12em" } as React.CSSProperties}>
          <p className="big">{all.length > 1 ? `g = ${all.map((p) => g(p.e)).join(" · ")}` : "g cannot be cut."}</p>
          <p>
            {all.length > 1
              ? `The factors have the orders ${and(all.map((p) => p.q))}. No other commuting factors have these orders and this product.`
              : `Its order ${n} is a power of one prime. If g = xy and x and y commute, one of the two has again order ${n} or more.`}
          </p>
          <p>
            {all.length > 1 && `The exponents make ${all.map((p) => p.e).join(" + ")} = ${s} = ${(s - 1) / n} · ${n} + 1. So the turns, one after the other, go round ${(s - 1) / n === 1 ? "once" : `${(s - 1) / n} times`} and one step more, to the dark point.`}
          </p>
        </div>
      </div>
    </>
  );
}

function Table() {
  const { m, n, k } = table.use();
  const at = (i: number, j: number) => cell(m, n, i, j);
  const [i, j] = [k % m, k % n];
  const [d, L] = [gcd(m, n), lcm(m, n)];
  const [x, y] = [at(i, 0)[0], at(0, j)[0]];
  const once = d === 1;
  return (
    <>
      <p>
        The numbers from 0 to {m * n - 1}: the row is the remainder modulo <Scrub value={m} min={1} max={7} label="The modulus of the rows" on={(v) => table.set({ m: v, k: Math.min(k, v * n - 1) })} />, the column the remainder modulo <Scrub value={n} min={1} max={7} label="The modulus of the columns" on={(v) => table.set({ n: v, k: Math.min(k, v * m - 1) })} />. Touch a place.
      </p>
      <div className="duo">
        <Places cols={upTo(n).map(String)} rows={upTo(m).map(String)} corner="" now={[i, j]} pick={(r, c) => at(r, c).length && table.set({ k: at(r, c)[0] })} look={(r, c) => (!at(r, c).length ? "none" : r === i && c === j ? "on" : once && ((r === i && c === 0) || (r === 0 && c === j)) ? "soft" : undefined)} label="The table of remainders">
          {(r, c) => at(r, c).slice(0, 1).join() + (at(r, c).length > 1 ? " …" : "")}
        </Places>
        <div className="duo__say" aria-live="polite" style={{ "--say": "12em" } as React.CSSProperties}>
          {once ? (
            <>
              <p className="big">
                {`${k === 1 ? "g" : `g${sup(k)}`} = g${sup(x)} · g${sup(y)}`}
              </p>
              <p>
                In the row of {k} the first number is {x}, in its column {y}. {x + y === k ? `Together they are ${k}.` : `Together they are ${x + y}, and ${x + y} − ${m * n} = ${k}.`}
              </p>
              <p>
                So for |g| = {m * n} the power g{sup(x)} has an order that divides {m}, and g{sup(y)} one that divides {n}. Every place is taken once.
              </p>
            </>
          ) : (
            <>
              <p className="big">Some places stay empty.</p>
              <p>
                In the place of {k} stand {and(at(i, j))}, for they differ by multiples of {L}. {m} and {n} have the common divisor {d}.
              </p>
              <p>So only {count(L, "place")} of {m * n} {L === 1 ? "is" : "are"} taken, and one cannot read off the pieces.</p>
            </>
          )}
        </div>
      </div>
    </>
  );
}

/** An element as a product of pieces, one for each prime (`pieces`), or the table in which one can read two pieces (`table`). */
export default function OwnPieces({ show = "pieces" }: { show?: "pieces" | "table" }) {
  return show === "table" ? <Table /> : <Pieces />;
}
