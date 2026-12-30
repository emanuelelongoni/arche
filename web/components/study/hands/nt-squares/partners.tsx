"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { partner, solutions, type Solution } from "./squares";
import "./squares.css";

const U = [3, 5, 7, 9, 11];

/** The solutions of kx + le = u with even k above and odd k below. The reader joins partners. */
export default function Partners() {
  const [u, setU] = useState(7);
  const [first, setFirst] = useState<Solution | null>(null);
  const [done, setDone] = useState<string[]>([]);
  const [says, setSays] = useState("");
  const begin = (v: number) => (setU(v), setFirst(null), setDone([]), setSays(""));
  const all = solutions(u);
  const touch = (s: Solution) => {
    if (!first || (first[0] - s[0]) % 2 === 0) return (setFirst(first && String(first) === String(s) ? null : s), setSays(""));
    const right = String(partner(first)) === String(s);
    if (right) (setDone([...done, String(first), String(s)]), setFirst(null), setSays(`Right: (${first.join(", ")}) and (${s.join(", ")}) are partners.`));
    else setSays(`(${s.join(", ")}) is not its partner.`);
  };
  const row = (even: boolean) => (
    <div className="sq__sols" role="group" aria-label={even ? "Even k, sign plus" : "Odd k, sign minus"}>
      <b>{even ? "+" : "−"}</b>
      {all
        .filter((s) => (s[0] % 2 === 0) === even)
        .map((s) => (
          <button key={String(s)} type="button" aria-pressed={!!first && String(first) === String(s)} disabled={done.includes(String(s))} onClick={() => touch(s)}>
            {s.join(" ")}
          </button>
        ))}
    </div>
  );
  const [k, l, x, e] = first ?? [1, 1, 1, 1];
  const t = Math.floor(e / (2 * k));
  return (
    <>
      <Choose names={U.map((v) => `u = ${v}`)} at={U.indexOf(u)} on={(i) => begin(U[i])} label="The number u" />
      <p>
        Each box is a solution <i>k l x e</i> of <i>kx</i> + <i>le</i> = {u} with odd <i>x</i> and <i>e</i> and <i>x</i> &lt; 2<i>l</i>. Touch one, and then its partner in the other row.
      </p>
      <p className="sq__names" aria-hidden="true">
        k l x e
      </p>
      {row(true)}
      {row(false)}
      <p aria-live="polite">
        {says}{" "}
        {first && `For (${first.join(", ")}) divide e = ${e} by 2k = ${2 * k}: the quotient is ${t}, the remainder ${e % (2 * k)}. ${t ? `So ${t} · 2l = ${2 * l * t} goes to x = ${x}.` : "So nothing has to be handed over."} Then exchange.`}
        {!first && done.length === all.length && "All are joined. The sum of the signs is 0."}
      </p>
    </>
  );
}
