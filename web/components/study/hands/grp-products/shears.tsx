"use client";

import type { CSSProperties } from "react";
import { Choose, kept } from "../kit";
import { order, size, upTo, type Group } from "../grp-cosets/groups";
import { El } from "../grp-cosets/parts";
import { and, count, tight } from "../grp-cosets/said";
import { C, direct, homs } from "./builds";
import { Grid } from "./grid";
import { automorphisms, sending } from "./twists";

const PAIRS: { n: number; m: number; name: string }[] = [
  { n: 2, m: 2, name: "C₂ × C₂" },
  { n: 2, m: 3, name: "C₂ × C₃" },
  { n: 4, m: 2, name: "C₄ × C₂" },
  { n: 4, m: 4, name: "C₄ × C₄" },
];
const given: { p: Group; homs: number; autos: number[][] }[] = PAIRS.map(({ n, m }) => {
  const p = direct(C(n), C(m));
  return { p, homs: homs(p, p).length, autos: automorphisms(p) };
});
const own = kept({ which: 0, x: 1, y: 3 });

/** An endomorphism of a product of two cyclic groups, given by the images of (1, 0) and (0, 1): is it an automorphism, a pair, a shear, an exchange? */
export default function Shears() {
  const { which, x, y } = own.use();
  const { n, m } = PAIRS[which];
  const { p, homs: total, autos } = given[which];
  const f = sending(p, n, x, y);
  const [inA, inB] = [(v: number) => v < n, (v: number) => v % n === 0];
  const keeps = (h: number[]) => inA(h[1]) && inB(h[n]);
  const good = f && new Set(f).size === size(p);
  const lost = f && f.flatMap((v, i) => (v || !i ? [] : [i]));
  const name = (v: number) => p.names[v];
  const bad = [
    { of: "(1, 0)", v: x, k: n },
    { of: "(0, 1)", v: y, k: m },
  ].find(({ v, k }) => k % order(p, v));
  const kind = !good
    ? ""
    : f.every((v, i) => v === i)
      ? "It is the identity."
      : keeps(f)
        ? "It carries each factor to itself, so it comes from automorphisms of the factors."
        : x === 1 && Math.floor(y / n) === 1
          ? `It is a shear: (1, 0) stays, and (0, 1) is pushed by ${y % n} in the first entry.`
          : y === n && x % n === 1
            ? `It is a shear: (0, 1) stays, and (1, 0) is pushed by ${Math.floor(x / n)} in the second entry.`
            : inB(x) && inA(y)
              ? n === m && x === n && y === 1
                ? "It exchanges the two entries."
                : "It exchanges the two factors."
              : "It is none of the simple ones, neither a pair nor a shear nor an exchange.";
  return (
    <>
      <Choose names={PAIRS.map((q) => q.name)} at={which} on={(i) => own.set({ which: i, x: 1, y: PAIRS[i].n })} label="Which product" />
      {[
        { of: "(1, 0)", now: x, put: (v: number) => own.set({ x: v }) },
        { of: "(0, 1)", now: y, put: (v: number) => own.set({ y: v }) },
      ].map((r) => (
        <div key={r.of} className="cels cels--row" role="group" aria-label={`Where ${r.of} goes`}>
          <p className="lab">{r.of} goes to</p>
          <div>
            {p.names.map((_, v) => (
              <El key={v} g={p} x={v} look={v === r.now ? "on" : undefined} pressed={v === r.now} label={`${r.of} goes to ${name(v)}`} on={() => r.put(v)} />
            ))}
          </div>
        </div>
      ))}
      <div className="duo">
        <Grid
          cols={upTo(n)}
          rows={upTo(m)}
          label="Where each element goes"
          cell={(j, i) => {
            const v = i + n * j;
            return (
              <El key={v} g={p} x={v} look={f ? (lost!.includes(v) ? "warm" : "soft") : "out"}>
                {f ? tight(p, f[v]) : "?"}
              </El>
            );
          }}
        />
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as CSSProperties}>
          <p className="big">{good ? "This is an automorphism." : f ? "A homomorphism, but not an automorphism." : "There is no such homomorphism."}</p>
          <p>
            {good
              ? kind
              : f
                ? `${lost!.length > 3 ? `${lost!.length} elements besides (0, 0) go` : `${and(lost!.map(name))} ${lost!.length === 1 ? "goes" : "go"}`} to (0, 0).`
                : `${bad!.k} times ${bad!.of} is (0, 0), but ${bad!.k} times ${name(bad!.v)} is not.`}
          </p>
          <p>
            Of the {size(p) ** 2} choices {total} give a homomorphism, and {autos.length} an automorphism. {autos.every(keeps) ? "All of these keep both factors." : `${count(autos.filter(keeps).length, "of these keeps", "of these keep")} both factors.`}
          </p>
        </div>
      </div>
    </>
  );
}
