"use client";

import { Choose, Scrub, kept } from "../kit";
import { One, count } from "../nt-division/parts";
import { modulo, primes } from "./prime";
import "../nt-division/division.css";
import "./whole.css";

const LIST = primes(541);
const own = kept({ i: 24, at: 0 });
const POLYNOMIALS = [
  { name: "X³ − X − 1", p: -1, q: -1, disc: "−23" },
  { name: "X³ − 3X − 1", p: -3, q: -1, disc: "81 = 3 · 3 · 3 · 3" },
  { name: "X³ + X + 1", p: 1, q: 1, disc: "−31" },
];
const KINDS = ["one prime ideal", "two, of the lengths 1 and 2", "three", "ramified"];
const kind = (b: ReturnType<typeof modulo>) => (b.some((x) => x.e > 1) ? 3 : b.length - 1);
const L = 132;

/** One of three polynomials of degree three modulo a prime of the reader's own: the blocks, and a count over all primes so far. */
export default function Blocks() {
  const { i, at } = own.use();
  const p = LIST[i];
  const { p: t, q: s, disc } = POLYNOMIALS[at];
  const b = modulo(p, t, s);
  const tally = [0, 0, 0, 0];
  for (const l of LIST.slice(0, i + 1)) tally[kind(modulo(l, t, s))]++;
  const roots = b.filter((x) => x.r !== undefined);
  let x = 0;
  const cells = b.flatMap((q, k) => Array.from({ length: q.e }, (_, j) => ({ q, key: `${k} ${j}`, x: (x += q.f) - q.f })));
  return (
    <>
      <p>
        Your prime number is <Scrub value={i} min={0} max={LIST.length - 1} px={9} label="The prime number" show={(k) => LIST[k]} on={(i) => own.set({ i })} />. Move on, and the primes are counted by what becomes of them.
      </p>
      <Choose names={POLYNOMIALS.map((q) => q.name)} at={at} on={(at) => own.set({ at })} label="The polynomial of θ" />
      <div className="duo">
        <div>
          <svg viewBox="0 0 412 84" className="art" role="img" aria-label={`The prime ideals above ${p}: ${KINDS[kind(b)]}`}>
            {cells.map(({ q, key, x }) => (
              <rect key={key} x={8 + x * L} y={12} width={q.f * L} height={60} rx={6} className="nt-block" data-twice={q.e > 1 || undefined} />
            ))}
          </svg>
          <div className="nt-books" style={{ gridTemplateColumns: "auto auto", marginTop: 14 }}>
            <span data-head="">up to {p}</span>
            <span data-head="">primes</span>
            {KINDS.map((k, j) => [
              <span key={k} style={{ textAlign: "left" }} data-on={j === kind(b) || undefined}>
                {k}
              </span>,
              <span key={`${k}n`} data-on={j === kind(b) || undefined}>
                {tally[j]}
              </span>,
            ])}
          </div>
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "16em" } as React.CSSProperties}>
          <p className="big">
            {p}{" "}
            {["is inert.", "splits into two prime ideals.", "splits completely.", b.length > 1 ? "splits and is ramified." : "is ramified."][kind(b)]}
          </p>
          <p>
            {roots.length ? (
              <>
                Modulo {p} the polynomial has the {roots.length === 1 ? "root" : "roots"}{" "}
                {roots.map((r, k) => (
                  <One key={r.r}>
                    {k > 0 && (k === roots.length - 1 ? "and " : "")}
                    {r.r}
                    {r.e > 1 ? ` (${r.e === 2 ? "twice" : "three times"})` : ""}
                    {k < roots.length - 2 ? ", " : k < roots.length - 1 ? " " : ""}
                  </One>
                ))}
                .{b.length === 2 && b[1].f === 2 ? " What is left has the degree 2 and no root." : ""}
              </>
            ) : (
              `Modulo ${p} the polynomial has no root, so it is irreducible.`
            )}
          </p>
          <p>
            {at === 1
              ? "Here the lengths 1 and 2 never occur together. For p ≠ 3 one root r modulo p brings others, since −1⁄(1 + r) is a root too. So such a prime is inert or splits completely."
              : `The discriminant is ${disc}, and only that prime is ramified. ${i < 40 ? "Go on, and compare the three other counts." : `About ${["one third", "one half", "one sixth"].join(", ")}: these are the parts to which the three other counts come close in the long run. We do not prove it here.`}`}
          </p>
        </div>
      </div>
    </>
  );
}
