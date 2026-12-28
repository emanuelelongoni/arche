"use client";

import type { CSSProperties } from "react";
import { Choose, kept } from "../kit";
import { D4, Q8, at, clock, generated, inverse, order, products, size, upTo, type Group } from "../grp-cosets/groups";
import { El } from "../grp-cosets/parts";
import { count, tight } from "../grp-cosets/said";
import { direct, quotient } from "./builds";
import { Grid } from "./grid";
import { relations, tally } from "./twists";
import { Raised } from "../grp-cosets/raised";

const C4: Group = { ...clock(4), names: ["e", "c", "c²", "c³"], sum: undefined };
/** Each factor with its shared element z of order two, and its elements sorted by their squares. */
const PARTS = [
  { g: D4, z: at(D4, "r²"), name: "D₄" },
  { g: Q8, z: at(Q8, "−1"), name: "Q₈" },
  { g: C4, z: 2, name: "C₄" },
].map((p) => ({ ...p, sorted: upTo(size(p.g)).sort((a, b) => p.g.t[a][a] - p.g.t[b][b] || a - b) }));
const JOINS = [
  [0, 2],
  [1, 2],
  [0, 0],
  [1, 1],
  [0, 1],
].map(([i, j]) => {
  const [a, b] = [PARTS[i], PARTS[j]];
  const [p, n] = [direct(a.g, b.g), size(a.g)];
  const word = (x: number) => {
    const [u, v] = [tight(a.g, x % n), tight(b.g, Math.floor(x / n))];
    return v === b.g.names[0] ? u : u === a.g.names[0] ? v : `${u}${v}`;
  };
  return { a, b, n, g: quotient(p, [0, a.z + n * b.z], `${a.name} ∘ ${b.name}`, word) };
});
const own = { count: kept({ which: 4, x: 5, y: 2 }), hunt: kept({ which: 0, r: 1, t: 4 }) };

/** Two groups that share their elements e and z. `count`: all pairs, each with its partner, and the squares. `hunt`: two elements r and t of the joined group, and the relations of Q₈ and of D₄. */
export default function Amalgam({ show = "count" }: { show?: "count" | "hunt" }) {
  return show === "count" ? <Count /> : <Hunt />;
}

function Count() {
  const { which, x, y } = own.count.use();
  const { a, b, n, g } = JOINS[which];
  const square = (p: typeof a, v: number) => p.g.t[v][v] === 0;
  const even = (u: number, v: number) => square(a, u) === square(b, v);
  const [px, py] = [a.g.t[x][a.z], b.g.t[y][b.z]];
  const dark = upTo(size(a.g) * size(b.g)).filter((i) => even(i % n, Math.floor(i / n))).length;
  const e = (v: number, p: typeof a) => (square(p, v) ? "e" : "z");
  return (
    <Raised>
      <Choose names={JOINS.map((j) => `${j.a.name} ∘ ${j.b.name}`)} at={which} on={(i) => own.count.set({ which: i, x: 1, y: 1 })} label="Which two groups are joined" />
      <div className="duo">
        <Grid
          cols={a.sorted.map((u) => tight(a.g, u))}
          rows={b.sorted.map((v) => tight(b.g, v))}
          corner="h \ g"
          label="All pairs (g, h)"
          cell={(i, j) => {
            const [u, v] = [a.sorted[j], b.sorted[i]];
            const here = (u === x && v === y) || (u === px && v === py);
            return (
              <El key={`${u},${v}`} g={a.g} x={u} look={even(u, v) ? "on" : undefined} ring={here} pressed={here} label={`(${a.g.names[u]}, ${b.g.names[v]})`} on={() => own.count.set({ x: u, y: v })}>
                {""}
              </El>
            );
          }}
        />
        <div className="duo__say" aria-live="polite" style={{ "--say": "14.5em" } as CSSProperties}>
          <p className="big">
            {dark} dark pairs give {dark / 2} elements with the square e.
          </p>
          <p>
            The two framed pairs ({tight(a.g, x)}, {tight(b.g, y)}) and ({tight(a.g, px)}, {tight(b.g, py)}) are the same element of the joined group. The squares of the two entries are {e(x, a)} and {e(y, b)}, so its square is {even(x, y) ? "e" : "z"}.
          </p>
          <p>
            The group has {size(g)} elements: {tally(g).map(([k, c]) => (k === 1 ? "one of order one" : `${c} of order ${k === 2 ? "two" : "four"}`)).join(", ")}.
          </p>
        </div>
      </div>
    </Raised>
  );
}

function Hunt() {
  const { which, r, t } = own.hunt.use();
  const { g } = JOINS[which];
  const nice = relations(g, r, t);
  const made = generated(g, [r, t]);
  const c = g.names.indexOf("c");
  const [r2, t2, turned, back] = [g.t[r][r], g.t[t][t], g.t[g.t[t][r]][inverse(g, t)], inverse(g, r)];
  const w = (x: number) => g.names[x];
  return (
    <Raised>
      <Choose names={JOINS.slice(0, 2).map((j) => `inside ${j.a.name} ∘ ${j.b.name}`)} at={which} on={(i) => own.hunt.set({ which: i, r: i ? 2 : 1, t: 4 })} label="Which joined group" />
      {(["r", "t"] as const).map((k) => (
        <div key={k} className="cels" role="group" aria-label={`The element ${k === "r" ? "u" : "t"}`}>
          <i className="cels__name" data-look={k === "t" ? "warm" : undefined}>
            {k === "r" ? "u" : "t"}
          </i>
          <div>
            {g.names.map((_, x) => {
              const now = (k === "r" ? r : t) === x;
              return <El key={x} g={g} x={x} look={now ? (k === "r" ? "on" : "warm") : undefined} pressed={now} label={`${k === "r" ? "u" : "t"} is ${w(x)}`} on={() => own.hunt.set(k === "r" ? { r: x } : { t: x })} />;
            })}
          </div>
        </div>
      ))}
      <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as CSSProperties}>
        <p className="big">{nice === "quaternion" ? "These two generate a quaternion group." : nice === "square" ? "These two generate the symmetries of a square." : "Neither the relations of Q₈ nor those of D₄."}</p>
        <p>
          u² = {w(r2)}, t² = {w(t2)}, and tut⁻¹ = {w(turned)}, while u⁻¹ = {w(back)}. {nice ? `So u has order four, t inverts it, and t² is ${nice === "quaternion" ? "u²" : "e"}.` : order(g, r) !== 4 ? "But u must have order four." : turned !== back ? "But t must turn u into its inverse." : "But t² must be u² or e."}
        </p>
        <p>
          Together they generate {count(made.length, "element")}. {products(g, made, generated(g, [c])).length === size(g) ? `With ${w(c)}, which commutes with everything, one gets the whole group.` : `Even with ${w(c)} one does not get the whole group.`}
        </p>
      </div>
    </Raised>
  );
}
