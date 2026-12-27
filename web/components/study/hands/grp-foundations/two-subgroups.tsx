"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { D4, S3, V4, residues, size, type Group } from "./groups";
import { commuting, drawn, inside, isNormal, isSubgroup, join, meet, products, union } from "./lattice";
import { beside, count } from "./said";
import { SubgroupDrawing } from "./subgroup-drawing";

const GROUPS = [
  { g: S3, name: "permutations of 1, 2, 3", h: 1, k: 2 },
  { g: residues(12), name: "clock with 12 hours", h: 2, k: 3 },
  { g: V4, name: "e, a, b, c", h: 1, k: 2 },
  { g: D4, name: "symmetries of a square", h: 2, k: 3 },
].map((x) => ({ ...x, d: drawn(x.g) }));

/** Opposite sides of the diamond: how often H ∩ K fits into H, and K into HK. */
function Diamond({ g, H, K, sum }: { g: Group; H: number[]; K: number[]; sum: boolean }) {
  const D = meet(H, K);
  const HK = products(g, H, K);
  const [side, other] = [H.length / D.length, K.length / D.length];
  const whole = isSubgroup(g, HK);
  const normal = isNormal(g, K);
  const hk = sum ? "H + K" : "HK";
  return (
    <>
      <p className="big">
        [H : H ∩ K] = {side}, and K has {side} {side === 1 ? "coset" : "cosets"} in {hk}.
      </p>
      <p>
        For H has {H.length} elements, H ∩ K has {D.length}, {hk} has {HK.length}, and K has {K.length}.
      </p>
      <p>
        {normal
          ? side === 1
            ? `K is normal, and both quotients have one element, since H lies in K.`
            : `K is normal. So both sides are groups, and they are isomorphic: ${hk.includes(" ") ? `(${hk})` : hk}/K and H/(H ∩ K).`
          : whole
            ? `K is not normal in the whole group, but ${hk} is a subgroup. So [${hk} : K] = [H : H ∩ K].`
            : `${hk} is not even a subgroup. The numbers agree all the same, but only cosets are matched, and no groups.`}
      </p>
      <p>{!normal && whole ? "" : isNormal(g, H) ? `H is normal too. So the other two sides belong together as well, with the index ${other}.` : ""}</p>
    </>
  );
}

/** Which of four subgroups are normal, and which are abelian. */
function Kept({ g, sets }: { g: Group; sets: [string, number[]][] }) {
  const table = sets.map(([name, s]) => ({ name, normal: isNormal(g, s), abelian: commuting(g, s) }));
  const [h, k, , j] = table;
  return (
    <>
      <ul className="holds holds--plain kept">
        {table.map((t) => (
          <li key={t.name}>
            <b>{t.name}</b>
            <span>
              {t.normal ? "normal" : "not normal"}, {t.abelian ? "abelian" : "not abelian"}
            </span>
          </li>
        ))}
      </ul>
      <p>
        {h.normal && k.normal
          ? `H and K are normal, and so are their intersection and their join. It cannot be otherwise.${h.abelian && k.abelian && !j.abelian ? " But abelian they are only one by one, not together." : ""}`
          : `${h.normal || k.normal ? "One of the two is" : "Neither of the two is"} ${h.normal || k.normal ? "not " : ""}normal, so nothing is promised. ${j.normal ? "All the same their join is normal." : "And their join is not normal."}`}
      </p>
    </>
  );
}

/** Two subgroups H and K, chosen in the drawing of all subgroups: their union (`union`), what they generate (`join`), the diamond with its indices (`diamond`), or which properties pass on (`kept`). */
export default function TwoSubgroups({ show = "union", group = 0 }: { show?: "union" | "join" | "diamond" | "kept"; group?: number | string }) {
  const [{ which, h, k, next }, put] = useState({ which: +group, h: GROUPS[+group].h, k: GROUPS[+group].k, next: "h" as "h" | "k" });
  const { g, d } = GROUPS[which];
  const [H, K] = [d.all[h], d.all[k]];
  const n = (i: number) => g.names[i];
  const names = (s: number[]) => s.map(n).join(", ");
  const both = join(g, H, K);
  const [m, j] = [meet(H, K), both].map((s) => d.all.findIndex((x) => String(x) === String(s)));
  const [x, y] = [H.find((a) => !K.includes(a)), K.find((a) => !H.includes(a))];
  const one = inside(H, K) || inside(K, H);
  const out = one ? -1 : g.times(x!, y!);
  const HK = products(g, H, K);
  const sum = which === 1;
  const times = (a: number, b: number) => (sum ? `${n(a)} + ${n(b)}` : beside(n(a), n(b)));
  const longer = both.find((a) => !HK.includes(a));
  return (
    <>
      <Choose names={GROUPS.map((x) => x.name)} at={which} on={(i) => put({ which: i, h: GROUPS[i].h, k: GROUPS[i].k, next: "h" })} label="Which group" />
      <p>
        Each dot is a subgroup, with the number of its elements. A line goes up to a larger one. Touch two of them, first <b className="subs__h">H</b> and then <b className="subs__k">K</b>.
      </p>
      <div className="duo">
        <SubgroupDrawing d={d} name={(i) => `The subgroup ${names(d.all[i])}`} text={(i) => d.all[i].length} left={(i) => (i === h ? "H" : "")} right={(i) => (i === k ? "K" : "")} mark={(i) => (show === "join" ? i === j : show === "union" || show === "diamond" ? i === m : false)} pick={(i) => put(next === "h" ? { which, h: i, k, next: "k" } : { which, h, k: i, next: "h" })} />
        <div className="duo__say" aria-live="polite" style={{ "--say": "17em" } as React.CSSProperties}>
          <p>
            <b className="subs__h">H</b> = {names(H)}
            <br />
            <b className="subs__k">K</b> = {names(K)}
          </p>
          {show === "union" ? (
            <>
              <p className="big">{one ? "The union is a subgroup." : "The union is not a subgroup."}</p>
              <p>{one ? (h === k ? "The two are the same." : `One contains the other, and the union is just the larger one.`) : `h = ${n(x!)} is only in H, and k = ${n(y!)} is only in K. Their ${sum ? "sum" : "product"} ${times(x!, y!)} = ${n(out)} is in neither.`}</p>
              <p>
                In common they have {names(d.all[m])}: {m === 0 ? "the smallest subgroup of all" : `the framed dot with ${d.all[m].length}`}.
              </p>
            </>
          ) : show === "diamond" ? (
            <Diamond g={g} H={H} K={K} sum={sum} />
          ) : show === "kept" ? (
            <Kept g={g} sets={[["H", H], ["K", K], ["H ∩ K", d.all[m]], ["H ∨ K", both]]} />
          ) : (
            <>
              <p className="big">
                The join has {count(both.length, "element")}
                {both.length === size(g) ? ", the whole group." : "."}
              </p>
              <p>
                The union has {union(H, K).length}. The {sum ? "sums h + k" : "products hk"} give {HK.length}
                {longer === undefined
                  ? HK.length === union(H, K).length ? ", and there is nothing to add." : ", and this is all. Two factors are enough here."
                  : `, for example not ${n(longer)}. So longer products are needed.`}
              </p>
              <p>{longer !== undefined && "Exchange the roles of H and K. Are the missing elements the same?"}</p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
