"use client";

import { useRef } from "react";
import { Choose, Grip, kept } from "../kit";
import { CASES } from "./roots";
import { exchange, isSymmetry } from "./square";
import "../fld-shared/tables.css";

/** The reader's own way to rename the roots: of X⁴ − 2, and of two equations of degree 3. */
const own = kept({ square: [1, 0, 2, 3], cubic: 1, three: [1, 0, 2] });
const NAMES = ["c", "ic", "−c", "−ic"];
const GIVEN = [
  { name: "exchange c and ic", p: [1, 0, 2, 3] },
  { name: "a quarter turn", p: [1, 2, 3, 0] },
  { name: "exchange c and −c", p: [2, 1, 0, 3] },
  { name: "exchange ic and −ic", p: [0, 3, 2, 1] },
];
const [W, H] = [440, 380];

/** Names that the reader pulls from place to place. Whoever stood there goes back. */
function Names({ at, names, p, on, pairs, flat }: { at: [number, number][]; names: string[]; p: number[]; on: (p: number[]) => void; pairs?: [number, number][]; flat?: boolean }) {
  const svg = useRef<SVGSVGElement>(null);
  const h = flat ? 170 : H;
  const P = at.map(([x, y]) => [W / 2 + x * (flat ? 95 : 130), h / 2 - y * 130].map((v) => +v.toFixed(1)));
  const go = (i: number, to: number) => to !== p[i] && on(exchange(p, i, to));
  const byPlace = P.map((_, i) => i).sort((i, j) => P[i][0] - P[j][0]);
  return (
    <svg ref={svg} viewBox={`0 0 ${W} ${h}`} className="art art--square" role="group" aria-label={names.map((n, i) => (p[i] === i ? `${n} stays` : `${n} goes to ${names[p[i]]}`)).join(", ")}>
      <path className="axis" d={flat ? `M14 ${h / 2}H${W - 14}` : `M20 ${h / 2}H${W - 20}M${W / 2} 14V${h - 14}`} />
      {pairs?.map(([i, j]) => <path key={i} className="gap" d={`M${P[p[i]].join(" ")}L${P[p[j]].join(" ")}`} />)}
      {flat && <circle cx={W / 2} cy={h / 2} r={3} fill="var(--ink-3)" />}
      {names.map((n, i) => {
        const [x, y] = P[p[i]];
        const side = Math.abs(x - W / 2) > 60 && !flat ? Math.sign(x - W / 2) : 0;
        return (
          <g key={i}>
            <text x={side ? x + side * 34 : x + (flat ? 0 : 30)} y={flat ? y - 26 : side ? y - 18 : y + 6} className="cap">
              {n}
            </text>
            <Grip
              svg={svg}
              x={x}
              y={y}
              now={p[i] + 1}
              min={1}
              max={p.length}
              says={p[i] === i ? "in its own place" : `in the place of ${names[p[i]]}`}
              kind={p[i] === i ? "a" : "b"}
              label={`Where ${n} goes`}
              move={(a, b) => go(i, P.map((q, k) => [Math.hypot(q[0] - a, flat ? 0 : q[1] - b), k]).sort((u, v) => u[0] - v[0])[0][1])}
              nudge={(d) => go(i, flat ? byPlace[Math.min(p.length - 1, Math.max(0, byPlace.indexOf(p[i]) + d))] : (p[i] + d + p.length) % p.length)}
            />
          </g>
        );
      })}
    </svg>
  );
}

const Goes = ({ names, p }: { names: string[]; p: number[] }) => (
  <p>
    {names.map((n, i) => (
      <span key={i}>
        <span className="keep">
          {n} ↦ {names[p[i]]}
        </span>
        {i < p.length - 1 && ", "}
      </span>
    ))}
  </p>
);
const plus = (a: string, b: string) => `${a} + ${b.startsWith("−") ? `(${b})` : b}`;

function Notice({ p }: { p: number[] }) {
  const good = isSymmetry(p);
  return (
    <>
      <p className="big">{good ? "Neither of the two sums notices." : "Both sums notice."}</p>
      <Goes names={NAMES} p={p} />
      <div className="eqs">
        {[[0, 2], [1, 3]].map(([i, j]) => (
          <p key={i} data-breaks={!good || undefined}>
            <span className="keep">{plus(NAMES[i], NAMES[j])} = 0</span> becomes <span className="keep">{plus(NAMES[p[i]], NAMES[p[j]])} = 0</span>
            {good ? ", true." : ", false."}
          </p>
        ))}
      </div>
    </>
  );
}

const two = (k: number) => (k % 2 ? "−√2" : "√2");

function Field({ p }: { p: number[] }) {
  if (!isSymmetry(p))
    return (
      <>
        <p className="big">Yours belongs to no automorphism.</p>
        <p>
          The number √2 is c², and it is also (−c)². After your renaming the first becomes ({NAMES[p[0]]})² = {two(p[0])}, and the second ({NAMES[p[2]]})² = {two(p[2])}. So √2 would have to go to two places at once.
        </p>
      </>
    );
  const turn = (p[1] - p[0] + 4) % 4 === 1;
  const still = p[0] === 0;
  return (
    <>
      <p className="big">Yours belongs to one automorphism.</p>
      <p>
        √2 = c² goes to ({NAMES[p[0]]})² = {two(p[0])}, and <span className="keep">i = ic / c</span> goes to <span className="keep">{`(${NAMES[p[1]]}) / (${NAMES[p[0]]})`}</span> = {turn ? "i" : "−i"}.
      </p>
      <p>
        {still
          ? turn
            ? "It is the identity, and nothing moves."
            : "It is the reflection of the whole plane in the real axis, restricted to L."
          : `The four corners are ${turn ? "turned" : "reflected"}, but the plane does not move with them: 1 stays where it is${p[0] % 2 ? ", and √2 goes to the other side of 0" : ", and √2 too"}.`}
      </p>
    </>
  );
}

const THREE = [
  { ...CASES[1], names: ["c", "ωc", "ω²c"] },
  { ...CASES[2], names: ["a", "b", "−a − b"] },
];

function Cubic({ which, p }: { which: number; p: number[] }) {
  const { names } = THREE[which];
  const round = (p[1] - p[0] + 3) % 3 === 1;
  if (!which)
    return (
      <>
        <p className="big">Allowed, as all six are.</p>
        <Goes names={names} p={p} />
        <p>
          The number ω = ωc / c {round ? "stays where it is" : "goes to ω²"}. No equation with rational coefficients between the three roots notices anything.
        </p>
      </>
    );
  return (
    <>
      <p className="big">{round ? "Allowed." : "Forbidden."}</p>
      <Goes names={names} p={p} />
      <p>
        {round
          ? p[0]
            ? "Each root goes to its own square minus 2, or to what one gets from it by doing this twice. So the equation b = a² − 2 stays true, and all others do too."
            : "Everybody is at home."
          : `The equation b = a² − 2 notices. The name a now stands at ${names[p[0]]}, and the square of this number minus 2 is ${names[(p[0] + 1) % 3]}. But the name b stands at ${names[p[1]]}.`}
      </p>
    </>
  );
}

/** The reader renames roots: which sums notice (`notice`), what happens to the whole field (`field`), and two equations of degree 3 (`cubic`). */
export default function Rename({ show = "notice" }: { show?: "notice" | "field" | "cubic" }) {
  const { square, cubic, three } = own.use();
  const third = show === "cubic";
  return (
    <>
      <p>{show === "notice" ? "Pull a name to another place. Whoever stood there goes back in exchange. The thick lines join the names with the sum 0." : show === "field" ? "This is how you renamed the four roots. Now ask what becomes of the other numbers in the field." : "Three roots, and again you may rename them."}</p>
      {third ? (
        <Choose names={THREE.map((c) => c.name)} at={cubic} on={(i) => own.set({ cubic: i })} label="Which equation" />
      ) : (
        <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.p.join() === square.join())} on={(i) => own.set({ square: GIVEN[i].p })} label="A renaming to begin with" />
      )}
      <div className="duo">
        {third ? (
          <Names key={cubic} at={THREE[cubic].at} names={THREE[cubic].names} p={three} on={(p) => own.set({ three: p })} flat={cubic === 1} />
        ) : (
          <Names at={CASES[3].at} names={NAMES} p={square} on={(p) => own.set({ square: p })} pairs={[[0, 2], [1, 3]]} />
        )}
        <div className="duo__say" aria-live="polite" style={{ "--say": show === "field" ? "14em" : "11em" } as React.CSSProperties}>
          {show === "notice" ? <Notice p={square} /> : show === "field" ? <Field p={square} /> : <Cubic which={cubic} p={three} />}
        </div>
      </div>
    </>
  );
}
