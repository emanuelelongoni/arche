"use client";

import { Choose, Scrub, kept } from "../kit";
import { gcd } from "../alg-structures/heaps";
import { GROUPS, holds } from "./fits";
import "../alg-shared/small.css";

const GIVEN = [
  { name: "4x + 8y = 0", k: [4, 8, 0] },
  { name: "2x + 2y = 0", k: [2, 2, 0] },
  { name: "3x − 4y = 0", k: [3, -4, 0] },
  { name: "0 = 0", k: [0, 0, 0] },
];
const own = kept({ k: [4, -8, 6] });
const X = ["x", "y", "z"];

/** The reader's own law kx + my + nz = 0 in Z/4 (`law`), and in which small commutative groups it holds (`models`). */
export default function OwnLaw({ show = "law" }: { show?: "law" | "models" }) {
  const { k } = own.use();
  const g = k.reduce(gcd, 0);
  const bad = k.findIndex((n) => n % 4 !== 0);
  const left = ((k[bad] % 4) + 4) % 4;
  const short = g === 0 ? "0 = 0" : g === 1 ? "x = 0" : `${g}x = 0`;
  return (
    <>
      <p style={{ fontSize: "1.1em" }}>
        {k.map((n, i) => (
          <span key={i} className="keep">
            {i > 0 && (n < 0 ? " − " : " + ")}
            <Scrub value={n} min={-12} max={12} label={`Coefficient of ${X[i]}`} show={(v) => (i ? Math.abs(v) : v < 0 ? `−${-v}` : v)} on={(v) => own.set({ k: k.map((o, j) => (j === i ? v : o)) })} />
            <i>{X[i]}</i>
          </span>
        ))}{" "}
        = 0
      </p>
      <Choose names={GIVEN.map((l) => l.name)} at={GIVEN.findIndex((l) => l.k.join() === k.join())} on={(i) => own.set({ k: GIVEN[i].k })} label="A law to begin with" />
      {show === "law" ? (
        <div aria-live="polite" style={{ minHeight: "5.4em" }}>
          <p className="big">{bad < 0 ? "It holds in ℤ/4, and it is not new." : "It does not hold in ℤ/4."}</p>
          <p>
            {bad < 0
              ? g
                ? `All three numbers are multiples of 4. So the law follows from 4x = 0, once for each letter.`
                : "It says nothing at all, and it holds in every group."
              : `Put 1 for ${X[bad]} and 0 for the other two. The left side is ${k[bad] < 0 ? `−${-k[bad]}` : k[bad]}, and modulo 4 this is ${left}, not 0.`}
          </p>
        </div>
      ) : (
        <div aria-live="polite">
          <p className="big">
            Your law says as much as {short}.
          </p>
          <p>
            {g === 0
              ? "Every commutative group is a model."
              : g === 1
                ? "Only the group with one element is a model."
                : `Put 0 for all letters but one, and you get ${k.filter((n) => n).map((n) => `${Math.abs(n)}x = 0`).filter((s, i, a) => a.indexOf(s) === i).join(", ")}. ${k.filter((n) => n).length > 1 ? `From these follows ${short}, as ${g} is their greatest common divisor. And from it follows your law.` : ""}`}{" "}
            The filled groups are models:
          </p>
          <div className="keyrow" role="list">
            {GROUPS.map((o) => {
              const yes = holds(o, g);
              return (
                <span key={o.join()} role="listitem" aria-label={`${o.map((n) => `ℤ/${n}`).join(" × ")}: ${yes ? "a model" : "no model"}`} style={{ padding: "5px 11px", borderRadius: 8, whiteSpace: "nowrap", boxShadow: "inset 0 0 0 1px var(--moss)", background: yes ? "var(--canopy)" : "none", color: yes ? "var(--air)" : "var(--ink-3)" }}>
                  {o.map((n) => `ℤ/${n}`).join(" × ")}
                </span>
              );
            })}
          </div>
        </div>
      )}
    </>
  );
}
