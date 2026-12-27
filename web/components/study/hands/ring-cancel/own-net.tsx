"use client";

import type { CSSProperties } from "react";
import { Scrub, kept } from "../kit";
import { Choose, Say, Up, count } from "../ring-shared/parts";
import { fraction, inverse, minus, paths, roundTrip, times, unit, type Table } from "./tables";
import "./own-net.css";

const table = (n: number, arrows: string): Table => {
  const a = unit(n).map((r) => r.map(() => 0));
  for (const w of arrows.split(" ")) if (w) a[Number(w[0]) - 1][Number(w[1]) - 1] = 1;
  return a;
};
const GIVEN = [
  { name: "the net of the text", a: table(4, "12 13 23 24 34") },
  { name: "every arrow forward", a: table(5, "12 13 14 15 23 24 25 34 35 45") },
  { name: "with a way back", a: table(4, "12 23 34 42") },
];
/** The reader's own arrows, as a table, and the pair of points that is looked at. */
const own = kept<{ a: Table; at: [number, number] }>({ a: GIVEN[0].a, at: [0, 3] });

const PLACE = [
  [60, 130],
  [190, 40],
  [190, 220],
  [330, 130],
  [440, 220],
];

function Net({ a, on }: { a: Table; on: number[] }) {
  return (
    <svg viewBox="0 0 500 270" className="art art--square" role="img" aria-label={a.flatMap((r, i) => r.flatMap((x, j) => (x ? [`${i + 1} to ${j + 1}`] : []))).join(", ") || "No arrows"}>
      {a.flatMap((r, i) =>
        r.flatMap((x, j) => {
          if (!x) return [];
          const lit = on.some((v, k) => v === i && on[k + 1] === j) ? "" : undefined;
          const [[p, q], [s, t]] = [PLACE[i], PLACE[j]];
          if (i === j) {
            const up = q < 100 || q === 130 ? -1 : 1;
            return [<path key={`${i}${j}`} className="netarrow" data-on={lit} d={`M${p - 11} ${q + up * 19}C${p - 34} ${q + up * 58} ${p + 34} ${q + up * 58} ${p + 11} ${q + up * 20}m-1 ${up * 13}l1 ${-up * 13}l12 ${up * 5}`} />];
          }
          const l = Math.hypot(s - p, t - q);
          const [ux, uy] = [(s - p) / l, (t - q) / l];
          // A little to one side, so that an arrow and the one back stand beside each other.
          const at = (d: number, side: number) => `${(p + ux * d - uy * side).toFixed(1)} ${(q + uy * d + ux * side).toFixed(1)}`;
          return [<path key={`${i}${j}`} className="netarrow" data-on={lit} d={`M${at(23, 6)}L${at(l - 24, 6)}M${at(l - 35, 12)}L${at(l - 24, 6)}L${at(l - 35, 0)}`} />];
        }),
      )}
      {a.map((_, i) => (
        <g key={i}>
          <circle cx={PLACE[i][0]} cy={PLACE[i][1]} r={20} className="netpoint" />
          <text x={PLACE[i][0]} y={PLACE[i][1] + 6} className="sym" style={{ fontStyle: "normal" }}>
            {i + 1}
          </text>
        </g>
      ))}
    </svg>
  );
}

/** Points and arrows of the reader's own, their table A, and the inverse of 1 − A beside it. `endless` speaks of nets with round trips. */
export default function OwnNet({ show = "count" }: { show?: "count" | "endless" }) {
  const { a, at } = own.use();
  const n = a.length;
  const [i, j] = [Math.min(at[0], n - 1), Math.min(at[1], n - 1)];
  const trip = roundTrip(a);
  const all = trip ? [] : paths(a, i, j);
  const inv = inverse(minus(unit(n), a));
  let longest = 0;
  if (!trip) for (let p = a; p.flat().some(Boolean); p = times(p, a)) longest++;
  const size = (to: number) => own.set({ a: table(to, a.flatMap((r, p) => r.flatMap((x, q) => (x && p < to && q < to ? [`${p + 1}${q + 1}`] : []))).join(" ")) });
  const flip = (p: number, q: number) => own.set({ a: a.map((r, x) => r.map((v, y) => (x === p && y === q ? 1 - v : v))) });
  const said = (w: number[]) => w.map((v) => v + 1).join(" → ");
  const head = (k: number) => <span key={k}>{k + 1}</span>;
  const grid = { "--n": n } as CSSProperties;
  const shown = inv && (show === "endless" || !trip);
  return (
    <Up>
      <p>
        {show === "count" ? "Your own net, with" : "Your net, with"} <Scrub value={n} min={2} max={5} px={26} label="Number of points" on={size} /> points. {show === "count" ? "Touch a place of the left table to draw an arrow from the point of its row to the point of its column, or to take it away." : trip ? "It has a round trip." : "It has no round trip yet. Draw an arrow back, or take the third example."}
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.a.join() === a.join())} on={(k) => own.set({ a: GIVEN[k].a, at: [0, GIVEN[k].a.length - 1] })} label="A net to begin with" />
      <div className="net">
        <Net a={a} on={trip ?? all[0] ?? []} />
        <div>
          <p>
            <i>A</i>
          </p>
          <div className="nettable" style={grid}>
            <span />
            {a.map((_, k) => head(k))}
            {a.flatMap((r, p) => [
              head(p),
              ...r.map((x, q) => (
                <button key={`${p}${q}`} type="button" aria-label={`Arrow from ${p + 1} to ${q + 1}`} aria-pressed={!!x} data-on={x ? "" : undefined} onClick={() => flip(p, q)}>
                  {x}
                </button>
              )),
            ])}
          </div>
        </div>
        <div>
          <p>
            the inverse of 1 − <i>A</i>
          </p>
          <div className="nettable" style={grid}>
            <span />
            {a.map((_, k) => head(k))}
            {a.flatMap((_, p) => [
              head(p),
              ...a.map((_, q) => (
                <button key={`${p}${q}`} type="button" aria-label={`From ${p + 1} to ${q + 1}`} aria-pressed={p === i && q === j} data-at="" data-some={shown && inv.top[p][q] ? "" : undefined} onClick={() => own.set({ at: [p, q] })}>
                  {shown ? fraction(inv.top[p][q], inv.over) : "–"}
                </button>
              )),
            ])}
          </div>
        </div>
      </div>
      <Say high="7em">
        {trip ? (
          <>
            <p className="big">{show === "count" ? `There is a round trip: ${said(trip)}.` : inv ? "1 − A has an inverse, and it does not count the paths." : "Here 1 − A has no inverse."}</p>
            <p>
              {show === "count"
                ? "One can go round as often as one likes, so there are endlessly many paths, and no power of A is 0. About such a net the theorem says nothing."
                : `Because of ${said(trip)} there are endlessly many paths from ${trip[0] + 1} to ${trip[0] + 1}. ${inv ? `But in the inverse there stands ${fraction(inv.top[trip[0]][trip[0]], inv.over)}. The sum of the powers has failed, and still there was something to find.` : "Change one arrow and look again."}`}
            </p>
          </>
        ) : (
          <>
            <p className="big">{all.length ? `From ${i + 1} to ${j + 1} there ${all.length === 1 ? "is 1 path" : `are ${all.length} paths`}.` : `No path leads from ${i + 1} to ${j + 1}.`}</p>
            <p>
              {all.length > 0 && `${all.map(said).join(", ")}${i === j ? ", the path without a step" : ""}. `}
              {longest ? `The longest path in your net has ${count(longest, "step")}, so A${longest + 1 > 1 ? "⁰¹²³⁴⁵⁶"[longest + 1] : ""} = 0.` : "There are no arrows. So A = 0, and one can only stay."} Touch another place of the right table.
            </p>
          </>
        )}
      </Say>
    </Up>
  );
}
