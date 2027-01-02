"use client";

import { useState } from "react";

export interface CountsState {
  n: number;
}
export const COUNTS: CountsState = { n: 20 };
const MOST = 400;

/** For each prime p dividing n: its full power, and the divisors of what is left, with those that are 1 modulo p. */
export function sylowCounts(n: number) {
  const out: { p: number; power: number; divisors: number[]; allowed: number[] }[] = [];
  for (let p = 2, rest = n; rest > 1; p++) {
    if (rest % p) continue;
    let power = 1;
    while (rest % p === 0) {
      rest /= p;
      power *= p;
    }
    const m = n / power;
    const divisors = Array.from({ length: m }, (_, i) => i + 1).filter((d) => m % d === 0);
    out.push({ p, power, divisors, allowed: divisors.filter((d) => d % p === 1) });
  }
  return out;
}

function verdict(n: number, rows: ReturnType<typeof sylowCounts>) {
  if (!rows.length) return "A group with one element is trivial.";
  if (rows.length === 1)
    return rows[0].p === n ? `${n} is prime. The only group is the cyclic one, and it is simple.` : `${n} is a power of ${rows[0].p}. Some element of order ${rows[0].p} commutes with all the others. It generates a normal subgroup, and no such group is simple.`;
  const forced = rows.filter((r) => r.allowed.length === 1).map((r) => r.p);
  if (!forced.length) return "For each of these primes more than one number is left. No line alone forces a normal subgroup.";
  const primes = forced.length === 1 ? `${forced[0]}` : `${forced.slice(0, -1).join(", ")} and for ${forced[forced.length - 1]}`;
  return `For ${primes} only 1 is allowed. No group with ${n} elements is simple.`;
}

/** What Sylow's theorem allows for a group with n elements, prime by prime. */
export function Counts({ state, onChange }: { state?: Partial<CountsState>; onChange?: (s: CountsState) => void }) {
  const [own, setOwn] = useState<CountsState>({ ...COUNTS, ...state });
  const [typed, setTyped] = useState(String(own.n));
  const set = (n: number) => {
    if (!Number.isInteger(n) || n < 1 || n > MOST) return;
    setOwn({ n });
    onChange?.({ n });
  };
  const step = (n: number) => {
    if (n < 1 || n > MOST) return;
    setTyped(String(n));
    set(n);
  };
  const rows = sylowCounts(own.n);
  return (
    <div className="counts" data-study="">
      <div className="counts__set">
        <button type="button" aria-label="One less" onClick={() => step(own.n - 1)}>
          −
        </button>
        <label>
          <input
            inputMode="numeric"
            value={typed}
            aria-label={`Number of elements, up to ${MOST}`}
            onChange={(e) => {
              setTyped(e.target.value);
              set(Number(e.target.value));
            }}
            onBlur={() => setTyped(String(own.n))}
          />
          elements
        </label>
        <button type="button" aria-label="One more" onClick={() => step(own.n + 1)}>
          +
        </button>
      </div>
      {rows.length > 0 && (
        <table className="counts__table">
          <thead>
            <tr>
              <th scope="col">prime</th>
              <th scope="col">order</th>
              <th scope="col">what the two conditions leave</th>
            </tr>
          </thead>
          <tbody>
            {rows.map((r) => (
              <tr key={r.p}>
                <th scope="row">{r.p}</th>
                <td>{r.power}</td>
                <td>
                  <span className="counts__row">
                    {r.divisors.map((d) => (
                      <span key={d} data-on={r.allowed.includes(d) || undefined} title={r.allowed.includes(d) ? `${d} is 1 modulo ${r.p}` : `${d} divides ${own.n / r.power}, and it is not 1 modulo ${r.p}`}>
                        {r.allowed.includes(d) ? <strong>{d}</strong> : <s>{d}</s>}
                      </span>
                    ))}
                  </span>
                </td>
              </tr>
            ))}
          </tbody>
        </table>
      )}
      <p className="pairs__say" aria-live="polite">
        {verdict(own.n, rows)}
      </p>
    </div>
  );
}
