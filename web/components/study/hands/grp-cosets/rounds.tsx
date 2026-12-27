"use client";

import type { CSSProperties } from "react";
import { Scrub, kept } from "../kit";
import { gcd, rounds, units, walk } from "./whole";
import { count, sup } from "./said";
import "./rounds.css";
import { Raised } from "./raised";

/** A number a and a modulus m. */
const own = kept<{ mine: { a: number; m: number } | null }>({ mine: null });

const Walk = ({ on, back }: { on: number[]; back: boolean }) => (
  <p className="unitrounds" data-back={back || undefined}>
    {on.map((x) => (
      <b key={x}>{x}</b>
    ))}
    <i>{back ? "and again" : ""}</i>
  </p>
);

/** Multiplying by a, modulo m: where the powers of a go (`powers`), or the rounds in which all classes with an inverse go (`all`). */
export default function Rounds({ show = "powers" }: { show?: "powers" | "all" }) {
  const { a, m } = own.use().mine ?? (show === "powers" ? { a: 2, m: 12 } : { a: 6, m: 7 });
  const d = gcd(a, m);
  const w = walk(a, m);
  const next = (a * w.at(-1)!) % m;
  const tail = w.indexOf(next);
  const [phi, k] = [units(m).length, w.length];
  return (
    <Raised>
      <p>
        Multiply by <Scrub value={a} min={1} max={30} px={10} label="The factor a" on={(a) => own.set({ mine: { a, m } })} /> modulo <Scrub value={m} min={3} max={37} px={10} label="The modulus m" on={(m) => own.set({ mine: { a, m } })} />
        {show === "powers" ? ", beginning with 1." : ". Each line is a round: from every number one goes to the next, and from the last to the first."}
      </p>
      <div className="rounds__all" data-tall={show === "all" || undefined}>
        {show === "powers" || d > 1 ? <Walk on={w} back={d === 1} /> : rounds(a, m).map((r) => <Walk key={r[0]} on={r} back={false} />)}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": show === "powers" ? "7.5em" : "8.5em" } as CSSProperties}>
        {d > 1 ? (
          <>
            <p className="big">1 does not come again.</p>
            <p>
              {a} and {m} have the common divisor {d}, and it divides every later number too. After {w.at(-1)} comes {next}
              {tail === w.length - 1 ? " for ever" : ""}.{show === "all" ? ` So ${a} has no inverse here, and one cannot come back. Take a factor that is coprime to ${m}.` : ""}
            </p>
          </>
        ) : show === "powers" ? (
          <>
            <p className="big">
              Back at 1 after {count(k, "step")}.
            </p>
            <p>
              {k > 1 ? `The number before the return is ${w.at(-1)}, and ${a} · ${w.at(-1)} = ${a * w.at(-1)!} ≡ 1. So ${w.at(-1)} is the inverse of ${a} modulo ${m}.` : `${a} is 1 modulo ${m}, and nothing moves.`}
            </p>
          </>
        ) : (
          <>
            <p className="big">
              {phi / k === 1 ? `One round with all ${phi} numbers.` : `${phi / k} rounds of ${count(k, "number")} each.`}
            </p>
            <p>
              There are {phi} numbers below {m} that are coprime to {m}, and {phi} = {phi / k} · {k}. So {a}
              {sup(k)} ≡ 1, and {k === phi ? "that is Euler's exponent itself" : `${a}${sup(phi)} = (${a}${sup(k)})${sup(phi / k)} ≡ 1 too`}.
            </p>
          </>
        )}
      </div>
    </Raised>
  );
}
