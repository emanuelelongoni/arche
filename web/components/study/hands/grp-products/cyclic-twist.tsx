"use client";

import { useMemo, type CSSProperties } from "react";
import { Choose, Scrub, kept } from "../kit";
import { order, size, upTo } from "../grp-cosets/groups";
import { gcd } from "../grp-cosets/whole";
import { El } from "../grp-cosets/parts";
import { and, count } from "../grp-cosets/said";
import { actions, powMod, twisted } from "./builds";
import { Grid } from "./grid";
import { centre, classOf, classSizes, commuting, powers, sameImage, tally } from "./twists";

/** The class equation, with equal sizes put together if there are many classes. */
const sum = (c: number[], n: number) => (c.length < 9 ? `The classes: ${n} = ${c.join(" + ")}` : `The classes: ${[...new Set(c)].map((k) => `${c.filter((v) => v === k).length} with ${k === 1 ? "one element" : `${k} elements`}`).join(", ")}.`);

type Show = "centre" | "powers" | "classes" | "orders";
/** Each view has an example of its own: n, m, the number t, and the element that is looked at. */
const own = {
  centre: kept({ n: 5, m: 4, t: 4, at: 10 }),
  powers: kept({ n: 7, m: 3, t: 2, at: 8 }),
  classes: kept({ n: 7, m: 3, t: 2, at: 1 }),
  orders: kept({ n: 8, m: 2, t: 3, at: 9 }),
};

/** The pairs (x, j) with x modulo n and j modulo m, multiplied by (x, j)(y, k) = (x + tʲy, j + k). */
export default function CyclicTwist({ show = "centre" }: { show?: Show }) {
  const { n, m, t, at } = own[show].use();
  const put = own[show].set;
  const g = useMemo(() => twisted(n, m, t), [n, m, t]);
  const ts = actions(n, m);
  const resize = (n: number, m: number) => {
    const may = actions(n, m);
    put({ n, m, t: may.includes(t) ? t : may.at(-1)!, at: n + 1 });
  };
  const pair = (x: number) => `(${x % n}, ${Math.floor(x / n)})`;
  const [x, j] = [at % n, Math.floor(at / n)];
  const o = order(g, at);
  const path = upTo(o).reduce<number[]>((p) => [...p, g.t[p.at(-1)!][at]], [0]);
  const mid = centre(g);
  const with_ = commuting(g, at);
  const mine = classOf(g, at);
  const act = powMod(t, j, n);
  const by = (v: number) => (v === 1 % n ? "it does nothing" : v === n - 1 ? "it changes the sign" : `it multiplies by ${v}`);
  const look = (v: number) => (show === "centre" ? (with_.includes(v) ? "on" : undefined) : show === "classes" ? (mine.includes(v) ? "on" : undefined) : show === "powers" ? (path.includes(v) ? "on" : undefined) : order(g, v) === 2 ? "on" : undefined);
  const tell = (v: number) => (show === "orders" ? order(g, v) : show === "powers" ? (path.includes(v) ? path.lastIndexOf(v) : "") : show === "centre" && mid.includes(v) ? "●" : "");
  const steps = upTo(o).map((i) => (powMod(powMod(t, j, n), i, n) * x) % n);
  const groups = sameImage(n, ts);
  const others = groups.find((c) => c.includes(t))!.filter((v) => v !== t);
  const twin = groups.filter((c) => !c.includes(t) && JSON.stringify(tally(twisted(n, m, c[0]))) === JSON.stringify(tally(g)));
  return (
    <>
      <p>
        x modulo <Scrub value={n} min={3} max={9} label="How many values x has" on={(n) => resize(n, m)} />, j modulo <Scrub value={m} min={2} max={6} label="How many values j has" on={(m) => resize(n, m)} />, and the generator of the second factor multiplies by
      </p>
      <Choose names={ts.map((v) => `t = ${v}`)} at={ts.indexOf(t)} on={(i) => put({ t: ts[i] })} label="The number t" />
      <div className="duo">
        <Grid
          cols={upTo(n)}
          rows={upTo(m)}
          corner="j \ x"
          label="All pairs (x, j)"
          cell={(i, k) => {
            const v = n * i + k;
            return show === "orders" ? (
              <El key={v} g={g} x={v} look={look(v)}>
                {order(g, v)}
              </El>
            ) : (
              <El key={v} g={g} x={v} look={look(v)} ring={v === at} pressed={v === at} label={pair(v)} on={() => put({ at: v })}>
                {tell(v)}
              </El>
            );
          }}
        />
        <div className="duo__say" aria-live="polite" style={{ "--say": show === "orders" ? "19.5em" : "13em" } as CSSProperties}>
          {show === "centre" && (
            <>
              <p className="big">{with_.length === size(g) ? `${pair(at)} commutes with everything.` : `${pair(at)} commutes with ${with_.length} of the ${size(g)} elements.`}</p>
              <p>
                The second entry {j} acts on x by t{j === 1 ? "" : <sup>{j}</sup>} = {act}: {by(act)}. {x === 0 ? "The first entry is 0, and no action moves it." : (t * x) % n === x ? `The first entry ${x} is not moved by the action, since ${t} · ${x} = ${x} modulo ${n}.` : `The first entry ${x} is moved by the action: ${t} · ${x} = ${(t * x) % n} modulo ${n}.`}
              </p>
              <p>A dot marks what commutes with everything: {mid.length === 1 ? "only the identity" : `${mid.length} elements`}.</p>
            </>
          )}
          {show === "powers" && (
            <>
              <p className="big">
                {pair(at)} has order {o}.
              </p>
              <p>
                {o === 1 ? "It is the identity." : x === 0 ? `The first entry stays 0, and the second walks by ${j} each time until it comes back.` : `The first entry walks by ${o > 8 ? `${steps.slice(0, 5).join(", ")}, …` : and(steps)}, and that makes ${steps.reduce((a, b) => a + b, 0)}, which is 0 modulo ${n}. ${j ? `The second walks by ${j} each time, and is back at 0 too.` : "The second stays 0."}`}
              </p>
              <p>
                In the table stands the exponent of each power. {x ? `In the first factor alone ${x} has order ${n / gcd(n, x)}.` : ""}
              </p>
            </>
          )}
          {show === "classes" && (
            <>
              <p className="big">{mine.length === 1 ? `${pair(at)} is conjugate only to itself.` : `${pair(at)} has ${mine.length} conjugates.`}</p>
              <p>{mine.length === 1 ? "It commutes with everything." : mine.every((v) => Math.floor(v / n) === 0) ? `They are all in the first row, with x = ${and(mine.map((v) => v % n))}: the products of ${x} with the powers of ${t}.` : `Conjugation never changes j here. ${mine.length === n ? "Every x occurs." : `Of the ${n} values of x only ${mine.length} occur.`}`}</p>
              <p>
                {sum(classSizes(g), size(g))}
              </p>
            </>
          )}
          {show === "orders" && (
            <>
              <p className="big">{t === 1 % n ? "Without a twist" : `With t = ${t}`}: {count(tally(g).find(([k]) => k === 2)?.[1] ?? 0, "element")} of order two.</p>
              <p>In the table stands the order of each element. Besides the identity there are {tally(g).filter(([k]) => k > 1).map(([k, c]) => `${c} of order ${k}`).join(", ")}.</p>
              <p>
                The powers of {t} are {and(powers(t, n))}. {others.length ? `${others.length === 1 ? `${others[0]} has the same powers and gives` : `${and(others)} have the same powers and give`} an isomorphic group.` : "No other t has the same powers."}
              </p>
              {groups.length > 1 && <p>{twin.length ? `t = ${and(twin.map((c) => c[0]))} has other powers, and yet the same numbers here. So these numbers do not decide whether the groups are isomorphic.` : "For every t with other powers the numbers are different, and so is the group."}</p>}
            </>
          )}
        </div>
      </div>
    </>
  );
}
