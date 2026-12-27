"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { D4, S3, V4, residues, size, upTo } from "./groups";
import { drawn, inside, join, meet, products, union } from "./lattice";
import { count } from "./said";
import "./two-subgroups.css";

const GROUPS = [
  { g: S3, name: "the permutations of 1, 2, 3", h: 1, k: 2 },
  { g: residues(12), name: "the clock with 12 hours", h: 2, k: 3 },
  { g: V4, name: "four elements e, a, b, c", h: 1, k: 2 },
  { g: D4, name: "the symmetries of a square", h: 2, k: 3 },
].map((x) => ({ ...x, d: drawn(x.g) }));
const [W, STEP] = [420, 92];

/** Two subgroups H and K, chosen in the drawing of all subgroups: their union (`union`), or what they generate (`join`). */
export default function TwoSubgroups({ show = "union" }: { show?: "union" | "join" }) {
  const [{ which, h, k, next }, put] = useState({ which: 0, h: GROUPS[0].h, k: GROUPS[0].k, next: "h" as "h" | "k" });
  const { g, d } = GROUPS[which];
  const [H, K] = [d.all[h], d.all[k]];
  const n = (i: number) => g.names[i];
  const names = (s: number[]) => s.map(n).join(", ");
  const place = (j: number): [number, number] => [d.at[j][0] * W, 30 + (d.top - d.at[j][1]) * STEP];
  const both = join(g, H, K);
  const [m, j] = [meet(H, K), both].map((s) => d.all.findIndex((x) => String(x) === String(s)));
  const [x, y] = [H.find((a) => !K.includes(a)), K.find((a) => !H.includes(a))];
  const one = inside(H, K) || inside(K, H);
  const out = one ? -1 : g.times(x!, y!);
  const HK = products(g, H, K);
  const sum = which === 1;
  const times = (a: number, b: number) => (sum ? `${n(a)} + ${n(b)}` : `${n(a)} ${n(b)}`);
  const longer = both.find((a) => !HK.includes(a));
  return (
    <>
      <Choose names={GROUPS.map((x) => x.name)} at={which} on={(i) => put({ which: i, h: GROUPS[i].h, k: GROUPS[i].k, next: "h" })} label="Which group" />
      <p>
        Each dot is a subgroup, with the number of its elements. A line goes up to a larger one. Touch two of them, first <b className="subs__h">H</b> and then <b className="subs__k">K</b>.
      </p>
      <div className="duo">
        <svg viewBox={`0 0 ${W} ${60 + d.top * STEP}`} className="art art--square subs" role="group" aria-label="The subgroups">
          {d.lines.map(([a, b]) => (
            <path key={`${a},${b}`} className="subs__line" d={`M${place(a).join(" ")}L${place(b).join(" ")}`} />
          ))}
          {d.all.map((s, i) => (
            <g
              key={i}
              className="subs__dot"
              transform={`translate(${place(i).join(" ")})`}
              role="button"
              tabIndex={0}
              aria-label={`The subgroup ${names(s)}${i === h ? ", which is H" : ""}${i === k ? ", which is K" : ""}`}
              data-mark={(show === "join" ? i === j : i === m) || undefined}
              onClick={() => put(next === "h" ? { which, h: i, k, next: "k" } : { which, h, k: i, next: "h" })}
              onKeyDown={(e) => {
                if (e.key !== "Enter" && e.key !== " ") return;
                e.preventDefault();
                e.currentTarget.dispatchEvent(new MouseEvent("click", { bubbles: true }));
              }}
            >
              <circle r={22} className="hit" />
              <circle r={17} className="subs__o" />
              <text y={6}>{s.length}</text>
              {i === h && (
                <text x={-27} y={-8} className="subs__h">
                  H
                </text>
              )}
              {i === k && (
                <text x={27} y={-8} className="subs__k">
                  K
                </text>
              )}
            </g>
          ))}
        </svg>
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
