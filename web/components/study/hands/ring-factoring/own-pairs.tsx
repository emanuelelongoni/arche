"use client";

import { Scrub, kept, signed } from "../kit";
import { dec } from "../numbers";
import { Choose, Say, Up } from "../ring-shared/parts";
import { isPrime, root } from "./polynomials";
import "../ring-circle/circle.css";

/** X⁴ + c, the pairing that is looked at, and a prime for the second part. */
const own = kept({ c: 1, way: 2, p: 7 });
const GIVEN = [1, 4, 2, 64, -9];
const PRIMES = Array.from({ length: 30 }, (_, i) => i).filter(isPrime);
const poly = (c: number) => `X⁴${c ? ` ${c < 0 ? "−" : "+"} ${Math.abs(c)}` : ""}`;

function Roots({ c, way }: { c: number; way: number }) {
  const r = Math.abs(c) ** 0.25;
  // Drawn on a scale of its own, so that small and large roots can both be seen.
  const size = c ? 34 + 26 * r : 0;
  const at = (k: number) => {
    const a = ((c > 0 ? 45 : 0) + 90 * k) * (Math.PI / 180);
    return [150 + size * Math.cos(a), 150 - size * Math.sin(a)].map((x) => Number(x.toFixed(2)));
  };
  const mate = way + 1;
  const others = [1, 2, 3].filter((k) => k !== mate);
  const seg = (a: number, b: number) => `M${at(a).join(" ")}L${at(b).join(" ")}`;
  return (
    <svg viewBox="0 0 300 300" className="art art--square" style={{ maxWidth: 380, margin: "0 auto" }} role="img" aria-label={c ? `The four roots of ${poly(c)}, root 1 joined with root ${mate + 1}` : "Four times the root 0"}>
      <path d="M10 150H290M150 10V290" className="axis" />
      {c !== 0 && <path d={seg(0, mate)} className="chord-a" style={{ strokeWidth: 4 }} />}
      {c !== 0 && <path d={seg(others[0], others[1])} className="chord-b" style={{ strokeWidth: 4 }} />}
      {[0, 1, 2, 3].map((k) => (
        <g key={k}>
          <circle cx={at(k)[0]} cy={at(k)[1]} r={7} className="bar" />
          {c !== 0 && (
            <text x={150 + (at(k)[0] - 150) * (1 + 22 / size) + (c < 0 && k % 2 ? 14 : 0)} y={150 + (at(k)[1] - 150) * (1 + 22 / size) + 6 + (c < 0 && k % 2 === 0 ? 14 : 0)} className="cap">
              {k + 1}
            </text>
          )}
        </g>
      ))}
    </svg>
  );
}

function Complex({ c, way }: { c: number; way: number }) {
  if (!c) return <p>All four roots are 0. So every way of joining them gives X² · X².</p>;
  const s = Math.sqrt(Math.abs(c));
  const t = Math.sqrt(2 * s);
  const whole = (v: number) => Math.abs(v - Math.round(v)) < 1e-9;
  let rounded = false;
  const n = (v: number) => {
    if (whole(v)) return String(Math.round(v));
    rounded = true;
    return dec(v, 3);
  };
  const m = (v: number, x: string) => (Math.abs(v - 1) < 1e-9 ? x : `${n(v)}${x}`);
  let [first, second, says] = ["", "", ""];
  if (c > 0 && way === 2) {
    [first, second] = [`X² − ${m(t, "X")} + ${n(s)}`, `X² + ${m(t, "X")} + ${n(s)}`];
    says = whole(t) ? "All coefficients are rational. So the polynomial splits over the rational numbers." : "The roots of each pair are conjugate, so the coefficients are real. They are not both rational.";
  } else if (c > 0 && way === 0) {
    [first, second] = [`X² − ${m(t, "iX")} − ${n(s)}`, `X² + ${m(t, "iX")} − ${n(s)}`];
    says = "These factors have coefficients that are not real, whatever positive number stands in the place of c.";
  } else if (c > 0) {
    [first, second] = [`X² − ${m(s, "i")}`, `X² + ${m(s, "i")}`];
    says = "These factors have coefficients that are not real, whatever positive number stands in the place of c.";
  } else if (way === 1) {
    [first, second] = [`X² − ${n(s)}`, `X² + ${n(s)}`];
    says = whole(s) ? "All coefficients are rational. So the polynomial splits over the rational numbers." : "The coefficients are real, and not rational.";
  } else {
    const u = Math.sqrt(s);
    const k = way === 0 ? "+" : "−";
    [first, second] = [`X² − ${n(u)}(1 ${k} i)X ${k} ${m(s, "i")}`, `X² + ${n(u)}(1 ${k} i)X ${k} ${m(s, "i")}`];
    says = "These factors have coefficients that are not real. Two of the roots are real, but they are not in one pair.";
  }
  // Which of the three pairings is rational?
  const good = (c > 0 && c % 4 === 0 && root(c / 4, 4)) || (c < 0 && root(-c, 2));
  return (
    <Up>
      <p className="big">
        ({first}) · ({second})
      </p>
      <p>
        {says}
        {rounded && " The numbers are rounded."}
      </p>
      <p>{good ? "One of the three ways is rational." : `None of the three ways is rational, and no root is. So ${poly(c)} is irreducible over the rational numbers.`}</p>
    </Up>
  );
}

function Fields({ c, p }: { c: number; p: number }) {
  const r = ((c % p) + p) % p;
  const all = Array.from({ length: p }, (_, i) => i);
  const s = all.find((x) => (x * x + r) % p === 0);
  const b = all.find((x) => (4 * x ** 4 - r) % p === 0);
  const f = `X⁴${r ? ` + ${r}` : ""}`;
  const plus = (v: number, x = "") => (v % p ? ` + ${v % p === 1 && x ? "" : v % p}${x}` : "");
  return (
    <Up>
      <p className="big">{!r ? `Modulo ${p} it is X⁴.` : s === undefined && b === undefined ? `Modulo ${p} it is irreducible.` : `Modulo ${p} it splits.`}</p>
      <p>
        {!r && "So it splits, as X² · X²."}
        {r > 0 && s !== undefined && `Case (a): −${r} is the square of ${s}. ${f} = (X²${plus(p - s)})(X²${plus(s)}).`}
        {s === undefined && b !== undefined && `Case (b): ${r} is 4b⁴ with b = ${b}. ${f} = (X²${plus(2 * (p - b), "X")}${plus(2 * b * b)})(X²${plus(2 * b, "X")}${plus(2 * b * b)}).`}
        {s !== undefined && b !== undefined && r > 0 && ` Case (b) holds as well, with b = ${b}. So there are different ways to write it as a product of two factors of degree 2.`}
        {s === undefined && b === undefined && `Neither −${r} nor ${r} fits: the one is no square, and the other is not 4b⁴.`}
      </p>
    </Up>
  );
}

/** The roots of X⁴ + c joined in pairs (`roots`), and the same polynomial modulo a prime (`fields`). */
export default function OwnPairs({ show = "roots" }: { show?: "roots" | "fields" }) {
  const { c, way, p } = own.use();
  return (
    <Up>
      <p>
        {show === "roots" ? "Your own number c in " : "Your polynomial "}
        <i>X</i>⁴ + <Scrub value={c} min={-25} max={70} px={9} label="The number c" on={(v) => own.set({ c: v })} />
        {show === "fields" && (
          <>
            , modulo <Scrub value={PRIMES.indexOf(p)} min={0} max={PRIMES.length - 1} px={24} label="The prime" show={(i) => PRIMES[i]} on={(i) => own.set({ p: PRIMES[i] })} />
          </>
        )}
        .
      </p>
      <Choose names={GIVEN.map((g) => `c = ${signed(g)}`)} at={GIVEN.indexOf(c)} on={(i) => own.set({ c: GIVEN[i] })} label="A number to begin with" />
      {show === "roots" ? (
        <div className="duo">
          <Roots c={c} way={way} />
          <div>
            <Choose names={["1 with 2", "1 with 3", "1 with 4"]} at={way} on={(i) => own.set({ way: i })} label="Which roots are joined" />
            <Say high="13em">
              <Complex c={c} way={way} />
            </Say>
          </div>
        </div>
      ) : (
        <Say high="7em">
          <Fields c={c} p={p} />
        </Say>
      )}
    </Up>
  );
}
