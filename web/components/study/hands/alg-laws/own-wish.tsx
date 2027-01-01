"use client";

import { Press } from "../alg-shared/press";
import { Choose, kept } from "../kit";
import { drop, least, type Wish } from "./tables";
import "../alg-shared/small.css";

const EIGHT = [0, 1, 2, 3, 4, 5, 6, 7];
const on = (u: number) => [4, 2, 1].map((b) => !!(u & b));
const many = (u: number) => on(u).filter(Boolean).length;
const GIVEN: { name: string; w: Wish }[] = [
  { name: "at least two", w: EIGHT.map((u) => many(u) > 1) },
  { name: "exactly one", w: EIGHT.map((u) => many(u) === 1) },
  { name: "x or both others", w: EIGHT.map((u) => u >= 3) },
  { name: "never", w: EIGHT.map(() => false) },
];
const own = kept({ w: EIGHT.map((u) => u === 2 || u === 3 || u === 6) as Wish });
const NAME = ["x", "y", "z"];
const at: Record<number, [number, number]> = { 0: [160, 292], 4: [60, 206], 2: [160, 206], 1: [260, 206], 6: [60, 114], 5: [160, 114], 3: [260, 114], 7: [160, 28] };
const said = (u: number) => {
  const names = NAME.filter((_, i) => on(u)[i]);
  return names.length === 3 ? "all three are on" : names.length === 2 ? `${names.join(" and ")} are on` : names.length ? `only ${names[0]} is on` : "all are off";
};
const joined = (parts: string[], single: boolean) => parts.map((p) => (single || !p.includes("∧") ? p : `(${p})`.replaceAll(" ", "\u00a0"))).join(" ∨ ");

/** A lamp and three switches: the reader says when it shall burn. Can it be built from "and" and "or" (`order`)? And with "not" (`all`)? */
export default function OwnWish({ show = "order" }: { show?: "order" | "all" }) {
  const { w } = own.use();
  const bad = drop(w);
  const n = w.filter(Boolean).length;
  const minimal = least(w).map((u) => NAME.filter((_, i) => on(u)[i]).join(" ∧ "));
  const full = EIGHT.filter((u) => w[u]).map((u) => NAME.map((l, i) => (on(u)[i] ? l : `not ${l}`)).join(" ∧ "));
  return (
    <>
      <p>{show === "order" ? "When shall the lamp burn? Press the positions of the three switches. A position stands above another one if more switches are on." : "Your wish is still here. Now you may use “not” as well."}</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.w.join() === w.join())} on={(i) => own.set({ w: GIVEN[i].w })} label="A wish to begin with" />
      <div className="duo duo--even">
        <svg viewBox="0 0 320 322" className="art art--square" role="group" aria-label="The eight positions of three switches" style={{ maxWidth: 400, margin: "0 auto" }}>
          {EIGHT.flatMap((u) => [4, 2, 1].filter((b) => !(u & b)).map((b) => <path key={`${u},${b}`} d={`M${at[u]}L${at[u | b]}`} className={show === "order" && bad?.[0] === u && bad[1] === (u | b) ? "hop hop-b" : "axis"} style={show === "order" && bad?.[0] === u && bad[1] === (u | b) ? { strokeWidth: 4 } : undefined} />))}
          {EIGHT.map((u) => (
            <Press key={u} x={at[u][0]} y={at[u][1]} pressed={w[u]} label={`The lamp burns if ${said(u)}`} on={() => own.set({ w: w.map((o, i) => (i === u ? !o : o)) })}>
              <circle r={21} fill={w[u] ? "var(--canopy)" : "var(--air-2)"} stroke="var(--canopy)" strokeWidth={1.4} />
              <text style={{ fontSize: 16, fontStyle: "italic", fill: w[u] ? "#fff" : "var(--ink)" }}>{u ? NAME.filter((_, i) => on(u)[i]).join("") : "–"}</text>
            </Press>
          ))}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "14em" } as React.CSSProperties}>
          {show === "all" ? (
            <>
              <p className="big">It can be built.</p>
              <p>{n ? `There ${n === 1 ? "is one position" : `are ${n} positions`} at which the lamp shall burn, so take ${n === 1 ? "one machine" : `${n} machines`}${n > 1 ? " and connect them with “or”" : ""}:` : "There is no position at which it shall burn. So take a machine that never does:"}</p>
              <p>{n ? joined(full, n === 1) : "x ∧ not x"}</p>
              {n > 3 && <p>There may be a shorter one. But this way never fails.</p>}
            </>
          ) : bad ? (
            <>
              <p className="big">It cannot be built.</p>
              <p>
                The lamp shall burn if {said(bad[0])}. But it shall be dark if {said(bad[1])}. So turning on {NAME[[4, 2, 1].indexOf(bad[1] - bad[0])]} would turn the lamp off.
              </p>
              <p>No machine from “and” and “or” does this.</p>
            </>
          ) : n === 0 || n === 8 ? (
            <>
              <p className="big">It cannot be built.</p>
              <p>{n ? "The lamp shall burn even if all switches are off, and no machine from “and” and “or” does this." : "The lamp shall be dark even if all switches are on, and no machine from “and” and “or” does this."} Turning on a switch would not turn it off, so here the other reason counts.</p>
            </>
          ) : (
            <>
              <p className="big">It can be built.</p>
              <p>{joined(minimal, minimal.length === 1)}</p>
              <p>{minimal.length === 1 && !minimal[0].includes("∧") ? "A wire from this switch to the lamp is enough." : "Turning on a switch never turns this lamp off, and it is neither always dark nor always burning."}</p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
