"use client";

import type { CSSProperties } from "react";
import { Choose, Scrub, kept } from "../kit";
import { D4, Q8, S3, all, clock, order, upTo, type Group } from "../grp-cosets/groups";
import { El } from "../grp-cosets/parts";
import { beside, count, tight } from "../grp-cosets/said";

const GROUPS: { g: Group; name: string; x: number; y: number }[] = [
  { g: S3, name: "into S₃", x: 1, y: 2 },
  { g: D4, name: "into the square", x: 4, y: 2 },
  { g: Q8, name: "into ±1, ±i, ±j, ±k", x: 4, y: 4 },
  { g: clock(12), name: "into the clock with 12 hours", x: 6, y: 6 },
];
const own = kept({ which: 0, m: 2, n: 2, x: 1, y: 2 });

/** Homomorphisms out of Cₘ × Cₙ: the reader says where the two generators go. They fit together exactly when the images commute. */
export default function Joined() {
  const { which, m, n, x, y } = own.use();
  const { g } = GROUPS[which];
  const may = (k: number) => all(g).filter((v) => k % order(g, v) === 0);
  const [xs, ys] = [may(m), may(n)];
  const [xy, yx] = [g.t[x][y], g.t[y][x]];
  const fit = xy === yx;
  const total = xs.flatMap((a) => ys.filter((b) => g.t[a][b] === g.t[b][a])).length;
  const pow = (v: number, k: number) => upTo(k).reduce((p) => g.t[p][v], 0);
  const w = (v: number) => g.names[v];
  const reset = (c: { m?: number; n?: number }) => own.set({ ...c, x: 0, y: 0 });
  return (
    <>
      <p>
        From C<sub className="csub">m</sub> × C<sub className="csub">n</sub> with m = <Scrub value={m} min={2} max={6} label="The order of the first factor" on={(m) => reset({ m })} /> and n = <Scrub value={n} min={2} max={6} label="The order of the second factor" on={(n) => reset({ n })} />
      </p>
      <Choose names={GROUPS.map((q) => q.name)} at={which} on={(i) => own.set({ which: i, m: 2, n: 2, x: GROUPS[i].x, y: GROUPS[i].y })} label="The group K into which the homomorphism goes" />
      {[
        { name: "(1, 0)", from: xs, now: x, put: (v: number) => own.set({ x: v }) },
        { name: "(0, 1)", from: ys, now: y, put: (v: number) => own.set({ y: v }) },
      ].map((r) => (
        <div key={r.name} className="cels cels--row" role="group" aria-label={`Where ${r.name} goes`}>
          <p className="lab">
            {r.name} goes to
          </p>
          <div>
            {r.from.map((v) => (
              <El key={v} g={g} x={v} look={v === r.now ? "on" : undefined} pressed={v === r.now} label={`${r.name} goes to ${w(v)}`} on={() => r.put(v)} />
            ))}
          </div>
        </div>
      ))}
      <div className="duo">
        <div className="ctable" role="img" aria-label={fit ? "The values of the homomorphism" : "No homomorphism"} style={{ "--n": n } as CSSProperties}>
          <i />
          {upTo(n).map((j) => (
            <i key={j}>{j}</i>
          ))}
          {upTo(m).map((i) => [
            <i key={`i${i}`}>{i}</i>,
            ...upTo(n).map((j) => {
              const [a, b] = [g.t[pow(x, i)][pow(y, j)], g.t[pow(y, j)][pow(x, i)]];
              return (
                <El key={`${i},${j}`} g={g} x={a} look={a === b ? "soft" : "warm"} under={a === b ? undefined : tight(g, b)} />
              );
            }),
          ])}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as CSSProperties}>
          <p className="big">{fit ? "The two images commute, and the maps fit together." : "The two do not fit together."}</p>
          <p>
            {fit
              ? `The table shows where each (i, j) goes: to ${w(x) === g.names[0] && w(y) === g.names[0] ? `${w(0)}, always` : g.sum ? `i · ${w(x)} + j · ${w(y)}` : `the i-th power of ${w(x)}, times the j-th power of ${w(y)}`}.`
              : `(1, 1) would have to go to ${beside(g, x, y)} = ${w(xy)}, and also to ${beside(g, y, x)} = ${w(yx)}. Yellow places have two values.`}
          </p>
          <p>
            There are {xs.length} choices for the first and {ys.length} for the second, so {xs.length * ys.length} pairs. {total === xs.length * ys.length ? "All of them fit" : `${count(total, "pair")} of them ${total === 1 ? "fits" : "fit"}`}, and so there {total === 1 ? "is one homomorphism" : `are ${total} homomorphisms`}.
          </p>
        </div>
      </div>
    </>
  );
}
