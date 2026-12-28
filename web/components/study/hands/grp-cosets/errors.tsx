"use client";

import { useState, type CSSProperties } from "react";
import { Choose } from "../kit";
import { conj, type Group } from "./groups";
import { own } from "./own-points";
import { El, Pieces } from "./parts";
import { SETTINGS, change, choices, cosetsOf, slip } from "./points";
import { count, list, tight } from "./said";
import { Raised } from "./raised";

/** An error as a number: 0 for the neutral element of A, and b for the shift by b. */
const zero = (g: Group, x: number) => (x === 0 ? "0" : g === SETTINGS.maps.g && x < 7 ? `${x}` : g.names[x]);

/** A section s of an abelian normal subgroup A: the errors f(x, y) with s(x)s(y) = f(x, y)s(xy) (`table`), and the equation that they satisfy for three cosets (`equation`). The coset A keeps e as its point. */
export default function Errors({ show = "table", groups = ["z10", "z4", "maps"] }: { show?: "table" | "equation"; groups?: string | string[] }) {
  const { now, points: all } = own.use();
  const offered = [groups].flat();
  const key = now && offered.includes(now) ? now : offered[0];
  const s = SETTINGS[key];
  const { g, h } = s;
  const cosets = cosetsOf(s);
  const points = (all[key] ?? s.points).map((p, i) => (i ? p : 0));
  const [three, setThree] = useState<Record<string, number[]>>({});
  const at = three[key] ?? [1, 1, 1];
  const [x, y, z] = at.map((i) => points[i]);
  const f = (a: number, b: number) => slip(s, points, a, b)[0];
  const to = (a: number, b: number) => slip(s, points, a, b)[1];
  const wrong = points.flatMap((a) => points.map((b) => [a, b])).filter(([a, b]) => f(a, b));
  const every = choices(s).filter((p) => p.includes(0));
  const right = every.filter((p) => p.every((a) => p.every((b) => p.includes(g.t[a][b])))).length;
  const add = (a: number, b: number) => g.t[a][b];
  const [xy, yz] = [to(x, y), to(y, z)];
  const moved = conj(g, x, f(y, z));
  const n = (v: number) => g.names[v];
  const one = wrong[0];
  const op = (a: number, b: number) => (g.sum ? `${n(a)} + ${n(b)}` : `${n(a)} after ${n(b)}`);
  return (
    <Raised>
      <Choose names={offered.map((k) => SETTINGS[k].name)} at={offered.indexOf(key)} on={(i) => own.set({ now: offered[i] })} label="The subgroup A and the group" />
      <div className="duo">
        <Pieces all={cosets} label="The cosets of A" under={`Each frame is a coset of A = {${list(g, h, 7)}}. Green: the element that is chosen in it. Touch another one to change the choice. In A itself it stays ${n(0)}.`}>
          {(v) => <El key={v} g={g} x={v} look={points.includes(v) ? "on" : undefined} pressed={points.includes(v)} label={`Choose ${n(v)}`} on={h.includes(v) ? undefined : () => own.set({ now: key, points: { ...all, [key]: change(s, points, v) } })} />}
        </Pieces>
        <div>
          {show === "table" ? (
            <div className="ctable points__table" role="img" aria-label={`The errors: ${points.map((a) => points.map((b) => zero(g, f(a, b))).join(", ")).join("; ")}`} style={{ "--n": points.length } as CSSProperties}>
              <i />
              {points.map((b) => (
                <i key={b}>{tight(g, b)}</i>
              ))}
              {points.map((a) => [
                <i key={`n${a}`}>{tight(g, a)}</i>,
                ...points.map((b) => (
                  <El key={`${a},${b}`} g={g} x={0} look={f(a, b) ? "warm" : "soft"}>
                    {zero(g, f(a, b))}
                  </El>
                )),
              ])}
            </div>
          ) : (
            (["x", "y", "z"] as const).map((name, i) => (
              <div key={name} className="cels" role="group" aria-label={`The coset ${name}`}>
                <i className="cels__name">{name}</i>
                <div>
                  {points.map((p, j) => (
                    <El key={j} g={g} x={p} look={at[i] === j ? "warm" : undefined} pressed={at[i] === j} label={`${name} is the coset of ${n(p)}`} on={() => setThree({ ...three, [key]: at.map((v, k) => (k === i ? j : v)) })} />
                  ))}
                </div>
              </div>
            ))
          )}
          <div className="duo__say" aria-live="polite" style={{ "--say": show === "table" ? "12em" : "13em" } as CSSProperties}>
            {show === "table" ? (
              <>
                <p className="big">{wrong.length ? `${count(wrong.length, "error")} in the table.` : "No error: the choice respects products."}</p>
                {one && (
                  <p>
                    {op(one[0], one[1])} is {n(add(one[0], one[1]))}. For this coset {n(to(one[0], one[1]))} is chosen, and the error is {zero(g, f(one[0], one[1]))}.
                  </p>
                )}
                <p>
                  With {n(0)} in A there are {every.length} choices. {right === 0 ? "Each of them has errors. So they belong to the group, and not to your choice." : right === 1 ? "One of them has no errors." : `${right} of them have no errors.`}
                </p>
              </>
            ) : (
              <>
                <p className="big">Both sides give {zero(g, add(f(x, y), f(xy, z)))}.</p>
                <p>
                  f(x, y) + f(xy, z) is {zero(g, f(x, y))} and {zero(g, f(xy, z))}, together {zero(g, add(f(x, y), f(xy, z)))}.
                </p>
                <p>
                  f(y, z) is {zero(g, f(y, z))}, and moved past s(x) = {n(x)} it is {zero(g, moved)}. With f(x, yz), which is {zero(g, f(x, yz))}, this makes {zero(g, add(moved, f(x, yz)))}.
                </p>
              </>
            )}
          </div>
        </div>
      </div>
    </Raised>
  );
}
