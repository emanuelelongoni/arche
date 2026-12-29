"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { and, minus, mod, upTo } from "../ring-quotient/integers";
import { powers } from "./count";
import "../ring-quotient/cells.css";

const GIVEN = [
  { u: 1, v: 1, n: 11, s: 4 },
  { u: 2, v: 1, n: 7, s: 3 },
  { u: 0, v: 1, n: 8, s: 3 },
  { u: 1, v: 1, n: 6, s: 2 },
];
const rule = (u: number, v: number) => [u ? `${u === 1 ? "" : u}s` : "", v ? `${v}` : ""].filter(Boolean).join(" + ") || "0";

/** One rule s² = us + v, its consequences calculated once, and the hours on a clock for which they are true. */
export default function OneRule() {
  const [{ u, v, n, s }, set] = useState(GIVEN[0]);
  const put = (c: Partial<{ u: number; v: number; n: number; s: number }>) => set({ u, v, n, s: Math.min(s, (c.n ?? n) - 1), ...c });
  const good = upTo(n).filter((x) => mod(x * x - u * x - v, n) === 0);
  const ok = good.includes(s);
  let power = 1;
  return (
    <>
      <p>
        My rule is <i>s</i>² = <Scrub value={u} min={0} max={3} label="How often s" on={(to) => put({ u: to })} /> · <i>s</i> + <Scrub value={v} min={0} max={3} label="The number that is added" on={(to) => put({ v: to })} />. Press an hour <i>s</i> on a clock with{" "}
        <Scrub value={n} min={2} max={16} label="How many hours" on={(to) => put({ n: to })} /> hours.
      </p>
      <Choose names={GIVEN.map((g) => `s² = ${rule(g.u, g.v)}, ${g.n} hours`)} at={GIVEN.findIndex((g) => g.u === u && g.v === v && g.n === n)} on={(i) => set(GIVEN[i])} label="A rule and a clock to begin with" />
      <div className="places" style={{ "--n": Math.max(n, 8), "--few": 8 } as React.CSSProperties}>
        {upTo(n).map((x) => (
          <button key={x} type="button" aria-label={`s = ${x}${good.includes(x) ? ", satisfies the rule" : ""}`} data-on={good.includes(x) ? "full" : undefined} data-now={x === s || undefined} onClick={() => put({ s: x })}>
            {x}
          </button>
        ))}
      </div>
      <p>
        These are the powers <i>s</i>¹ to <i>s</i>⁸. The small line is what the rule makes of the power: if <i>s</i>ᵏ is <i>as</i> + <i>b</i>, multiply by <i>s</i> and replace <i>s</i>² to get the next. Below it stands the power itself on the clock.
      </p>
      <div className="places" style={{ "--n": 8, "--few": 4 } as React.CSSProperties}>
        {powers(u, v, 8).map(([a, b], i) => {
          power = mod(power * s, n);
          return (
            <span key={i} data-on={mod(a * s + b, n) === power ? "part" : "none"}>
              <span>
                <small>{rule(a, b)}</small>
                {power}
              </span>
            </span>
          );
        })}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6em" } as React.CSSProperties}>
        <p className="big">{ok ? `${s} satisfies the rule, and all the formulas are true for it.` : `${s} does not satisfy the rule: ${s}² is ${mod(s * s, n)}, but the rule asks for ${mod(u * s + v, n)}.`}</p>
        <p>
          {ok ? "The formulas were calculated once, without asking what s is." : "The first formula says s = s and is always true. The second is the rule itself, so it is false here. From the third power on nothing is promised. At the light places the formula happens to be true all the same."}{" "}
          {good.length ? (ok && good.length === 1 ? "On this clock it is the only one." : `On this clock the rule holds for ${and(good)}.`) : `On this clock no hour satisfies the rule.`}
        </p>
      </div>
    </>
  );
}

const STARTS: [number, number][] = [
  [2, 1],
  [3, 3],
  [8, -5],
  [0, 0],
];
/** A sequence in which each term is the sum of the two before it, from the reader's first two terms. */
export function TwoTerms() {
  const [[a, b], set] = useState([2, 1]);
  const [k, press] = useState(6);
  const terms = [a, b];
  while (terms.length < 14) terms.push(terms.at(-1)! + terms.at(-2)!);
  const [f, g] = powers(1, 1, 13)[k - 1];
  const term = (x: number) => (x < 0 ? `(${minus(x)})` : `${x}`);
  return (
    <>
      <p>
        My sequence begins with <Scrub value={a} min={-9} max={9} label="The first term" on={(x) => set([x, b])} /> and <Scrub value={b} min={-9} max={9} label="The second term" on={(x) => set([a, x])} />. Press a term, from number 1 on.
      </p>
      <Choose names={STARTS.map(([x, y]) => `${minus(x)} and ${minus(y)}`)} at={STARTS.findIndex(([x, y]) => x === a && y === b)} on={(i) => set(STARTS[i])} label="Two terms to begin with" />
      <div className="places" style={{ "--n": 7, "--few": 5 } as React.CSSProperties}>
        {terms.map((t, i) => (
          <button key={i} type="button" aria-label={`Term ${i}: ${minus(t)}`} data-now={i === k || undefined} data-on={i < 2 ? "part" : undefined} disabled={!i} onClick={() => press(i)}>
            <span>
              <small>{i}</small>
              {minus(t)}
            </span>
          </button>
        ))}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "5.5em" } as React.CSSProperties}>
        <p className="big">
          {f} · {term(b)} + {g} · {term(a)} = {minus(terms[k])}
        </p>
        <p>
          <i>D</i> done {k === 1 ? "once" : `${k} times`} is {rule(f, g).replace("s", "D")}, for every sequence in which each term from the third on is the sum of the two before it. A number alone means that many times the sequence itself. {a || b ? "Only the first two terms are yours." : "From two zeros nothing but zeros can come."}
        </p>
      </div>
    </>
  );
}
