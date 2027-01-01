"use client";

import type { CSSProperties, ReactNode } from "react";
import { Choose, kept } from "../kit";
import { D4, S3, all, at, clock, conj, doubleCosets, fault, generated, inside, inverse, isSubgroup, leftCosets, meet, middle, overlap, products, same, size, sorted, touch, ways, type Group } from "./groups";
import { El, PickSet, Pieces, type Look } from "./parts";
import { and, beside, count, list, often, tight } from "./said";
import { Raised } from "./raised";

/** Two subsets of a group, one product hk that is looked at, an element x to stand in the middle, and a third subgroup. */
interface Pair {
  which: number;
  h: number[];
  k: number[];
  /** The product that is looked at. */
  now: [number, number];
  x: number;
  l: number[];
}
const by = (g: Group, ...names: string[]) => sorted(names.map((n) => at(g, n)));
const C12 = clock(12);
const GROUPS: { g: Group; name: string; first: Omit<Pair, "which"> }[] = [
  { g: S3, name: "permutations of 1, 2, 3", first: { h: by(S3, "e", "(1 2)"), k: by(S3, "e", "(1 2)"), now: [1, 0], x: at(S3, "(1 3)"), l: all(S3) } },
  { g: C12, name: "clock with 12 hours", first: { h: [0, 2, 4, 6, 8, 10], k: [0, 3, 6, 9], now: [2, 3], x: 1, l: all(C12) } },
  { g: D4, name: "symmetries of a square", first: { h: by(D4, "e", "s"), k: by(D4, "e", "sr"), now: [at(D4, "s"), at(D4, "sr")], x: at(D4, "r"), l: by(D4, "e", "s", "r²", "sr²") } },
];
const own = kept<{ v: Pair | null }>({ v: null });
/** What each part of a text begins with, as long as the reader has not chosen anything: the number of the group. */
const start = (n: number): Pair => ({ which: n, ...GROUPS[n].first });
/** The product to look at, if the old one is gone. */
const look = (h: number[], k: number[], now: [number, number]): [number, number] => [h.includes(now[0]) ? now[0] : (h.at(-1) ?? 0), k.includes(now[1]) ? now[1] : (k.at(-1) ?? 0)];

const Big = ({ children }: { children: ReactNode }) => <p className="big">{children}</p>;
const why = (g: Group, s: number[], name: string) => {
  const f = fault(g, s);
  return f === null ? "" : f === "e" ? `${name} does not contain ${g.names[0]}` : `${beside(g, ...f)} = ${g.names[g.t[f[0]][f[1]]]} is not in ${name}`;
};
const op = (g: Group, a: string, b: string) => (g.sum ? `${a} + ${b}` : a + b);

function Ways({ g, h, k, now }: Pair & { g: Group }) {
  const hk = products(g, h, k);
  if (!hk.length) return <Big>There is nothing to multiply.</Big>;
  const often_ = hk.map((x) => ways(g, h, k, x).length);
  const [lo, hi] = [Math.min(...often_), Math.max(...often_)];
  const [mine, both] = [ways(g, h, k, g.t[now[0]][now[1]]), meet(h, k)];
  const subs = isSubgroup(g, h) && isSubgroup(g, k);
  const p = g.names[g.t[now[0]][now[1]]];
  return (
    <Raised>
      <Big>
        {count(h.length * k.length, g.sum ? "sum" : "product")}, {count(hk.length, "element")}. {lo === hi ? (hk.length === 1 ? `It is written ${often(lo)}.` : `Each is written ${often(lo)}.`) : `Some are written ${often(lo)}, some ${often(hi)}.`}
      </Big>
      <p>
        {p} = {mine.slice(0, 4).map((w) => beside(g, ...w)).join(" = ")}
        {mine.length > 4 && " = …"}
      </p>
      <p>
        H ∩ K {both.length ? `= {${list(g, both, 7)}}, with ${count(both.length, "element")}` : "is empty"}
        {subs ? ", the same number." : "."}
        {!subs && ` But ${[why(g, h, "H"), same(h, k) ? "" : why(g, k, "K")].filter(Boolean).join(", and ")}.${lo === hi ? (lo === both.length ? " Here it comes out evenly all the same." : " It comes out evenly, but with another number.") : ""}`}
      </p>
    </Raised>
  );
}

function Pass({ g, h, k, now, set }: Pair & { g: Group; set: (c: Partial<Pair>) => void }) {
  const [a, b] = now;
  const n = (x: number) => g.names[x];
  const p = g.t[a][b];
  const both = meet(h, k);
  if (!isSubgroup(g, h) || !isSubgroup(g, k)) {
    const bad = ways(g, h, k, p).map(([u]) => g.t[inverse(g, a)][u]).find((x) => !both.includes(x));
    return (
      <>
        <Big>Your sets are not both subgroups.</Big>
        <p>{[why(g, h, "H"), same(h, k) ? "" : why(g, k, "K")].filter(Boolean).join(", and ")}. {bad !== undefined && `From one way of writing ${n(p)} to another leads x = ${n(bad)}, which is not in both sets.`}</p>
      </>
    );
  }
  return (
    <Raised>
      <p className="lab">take an x from H ∩ K across</p>
      <div className="cels cels--row">
        <div>
          {both.map((x) => (
            <El key={x} g={g} x={x} look="soft" label={`Take ${n(x)} across`} on={() => set({ now: [g.t[a][x], g.t[inverse(g, x)][b]] })} />
          ))}
        </div>
      </div>
      <Big>
        {n(p)} = {beside(g, a, b)}
      </Big>
      <p>
        {both.length === 1
          ? `Only ${n(0)} is in both, so nothing can be taken across. ${n(p)} is written in one way only.`
          : `${both.length === 2 ? `There is one other way.` : `There are ${both.length - 1} other ways, one for each x except ${n(0)}.`} ${both
              .filter((x) => x)
              .slice(0, 3)
              .map((x) => `x = ${n(x)} gives ${beside(g, g.t[a][x], g.t[inverse(g, x)][b])}`)
              .join(", and ")}${both.length > 4 ? ", and so on" : ""}.`}
      </p>
    </Raised>
  );
}

function Slabs({ g, h, k }: Pair & { g: Group }) {
  const hk = products(g, h, k);
  const [slabs, both] = [hk.length / k.length, meet(h, k)];
  const names = h.filter((x) => k.includes(g.t[inverse(g, h[0])][x]));
  const other = h.find((x) => !both.includes(x));
  const mine = other === undefined ? names : h.filter((x) => k.includes(g.t[inverse(g, other)][x]));
  return (
    <Raised>
      <Big>
        HK is made of {count(slabs, "slab")} with {count(k.length, "element")}{slabs === 1 ? "." : ` each: ${hk.length} in all.`}
      </Big>
      <p>
        {count(h.length, "element")} of H {h.length === 1 ? "names" : "name"} {slabs === 1 ? "one slab" : `${slabs} slabs`}. {h.length === 1 ? "" : both.length === 1 ? "No two name the same one, for only the identity is in both subgroups." : slabs === 1 ? "H lies in K, so they all name K itself." : `Each slab has ${both.length} names. ${and(mine.map((x) => g.names[x]))} name the same slab.`}
      </p>
      <p>
        H ∩ K = {"{"}
        {list(g, both)}
        {"}"}, and <span className="cnum">{h.length} · {k.length} / {both.length} = {hk.length}</span>.
      </p>
    </Raised>
  );
}

function Orders({ g, h, k }: Pair & { g: Group }) {
  const [hk, kh] = [products(g, h, k), products(g, k, h)];
  const n = (x: number) => g.names[x];
  if (same(hk, kh)) {
    const [a, b] = h.flatMap((a) => k.map((b) => [a, b])).find(([a, b]) => g.t[a][b] !== g.t[b][a]) ?? [0, 0];
    const [b2, a2] = a ? ways(g, k, h, g.t[a][b])[0] : [0, 0];
    return (
      <>
        <Big>
          {op(g, "H", "K")} = {op(g, "K", "H")}. It is a subgroup with {count(hk.length, "element")}{hk.length === size(g) ? ", the whole group." : "."}
        </Big>
        <p>
          {g.sum
            ? "The order of a sum does not matter, so this is always so here."
            : a
              ? `The elements need not commute: ${beside(g, a, b)} = ${n(g.t[a][b])}, but ${beside(g, b, a)} = ${n(g.t[b][a])}. With k in front one needs other letters: ${n(g.t[a][b])} = ${beside(g, b2, a2)}.`
              : "Here even each h commutes with each k."}
        </p>
      </>
    );
  }
  const [a, b] = h.flatMap((a) => k.map((b) => [a, b])).find(([a, b]) => !hk.includes(g.t[b][a]))!;
  const y = inverse(g, g.t[b][a]);
  return (
    <Raised>
      <Big>HK ≠ KH. Neither is a subgroup.</Big>
      <p>
        {beside(g, b, a)} = {n(g.t[b][a])} is in KH, but not in HK. Its inverse {n(y)} = {beside(g, inverse(g, a), inverse(g, b))} is in HK. So HK does not contain the inverse of each of its elements.
      </p>
      {size(g) % hk.length > 0 && (
        <p>
          One could also have counted: {hk.length} does not divide {size(g)}.
        </p>
      )}
    </Raised>
  );
}

function Middle({ g, h, k, x }: Pair & { g: Group }) {
  const n = (y: number) => g.names[y];
  const piece = middle(g, h, x, k);
  const [o, conjugate] = [overlap(g, h, x, k), sorted(k.map((y) => conj(g, x, y)))];
  const pieces = doubleCosets(g, h, k);
  const moved = piece.find((y) => !same(overlap(g, h, y, k), o));
  const G = g.sum ? "g + K − g" : "gKg⁻¹";
  return (
    <Raised>
      <Big>
        From {n(x)} one reaches {piece.length === 1 ? "only itself" : `${piece.length} elements`}.
      </Big>
      <p>
        {G} = {"{"}
        {list(g, conjugate)}
        {"}"}. It has {count(o.length, "element")} in common with H, so each element is written {often(o.length)}: <span className="cnum">{h.length} · {k.length} / {o.length} = {piece.length}</span>.
      </p>
      {moved !== undefined && (
        <p>
          Touch {n(moved)}. It lies in the same piece, and there the overlap is {"{"}
          {list(g, overlap(g, h, moved, k))}
          {"}"}, another subgroup of the same size.
        </p>
      )}
      <p>
        The whole group: {pieces.length === 1 ? "this one piece." : `${pieces.map((p) => p.length).join(" + ")} = ${size(g)}.`}
      </p>
    </Raised>
  );
}

function Third({ g, h, k, l }: Pair & { g: Group }) {
  const [left, right] = [products(g, h, meet(k, l)), meet(products(g, h, k), l)];
  const [jl, jr] = [generated(g, [...h, ...meet(k, l)]), meet(generated(g, [...h, ...k]), l)];
  const permute = same(products(g, h, k), products(g, k, h));
  const under = inside(h, l);
  const s = (o: number[]) => `{${list(g, o)}}`;
  return (
    <Raised>
      <Big>
        {under ? "H lies in L, and the law holds." : same(left, right) ? "H does not lie in L. Here both sides agree all the same." : "H does not lie in L, and the law fails."}
      </Big>
      <p>
        H(K ∩ L) = {s(left)}
        {same(left, right) ? <> = HK ∩ L</> : <>, but HK ∩ L = {s(right)}</>}
      </p>
      <p>
        With joins: {same(jl, jr) ? "" : "not equal. "}⟨H, K ∩ L⟩ {same(jl, jr) ? "and" : `has ${jl.length},`} ⟨H, K⟩ ∩ L {same(jl, jr) ? `are both ${s(jl)}.` : `has ${count(jr.length, "element")}.`} {under && (permute ? "H and K permute." : `H and K do not permute${same(jl, jr) ? ", and nothing goes wrong here" : ""}.`)}
      </p>
    </Raised>
  );
}

const SAY = { ways: "13em", pass: "15em", slabs: "13em", orders: "14em", middle: "17em", third: "16em" };

/** What the colours in the drawing of the group say. */
const KEY: Partial<Record<keyof typeof SAY, string>> = {
  slabs: "Each frame is a coset of K. Those that make up HK are coloured, and the elements of H have a ring.",
  orders: "Green: in HK and in KH. Pale green: only in HK. Orange: only in KH.",
  middle: "Each frame is one piece. Touch another element to put it in the middle.",
  third: "The elements of L have a ring. Green: on both sides. Orange: only in HK ∩ L. Pale green: only in H(K ∩ L).",
};

/**
 * Two subsets H and K of a group, chosen by the reader: how often each product is written (`ways`), an element taken across
 * the gap (`pass`), the slabs of HK (`slabs`), HK and KH (`orders`), an element in the middle (`middle`), a third subgroup (`third`).
 * `begin` is the number of the group with which the text begins.
 */
export default function OwnPair({ show = "ways", begin = "0" }: { show?: keyof typeof SAY; begin?: string }) {
  const v = own.use().v ?? start(+begin);
  const { which, h, k, now, x, l } = v;
  const g = GROUPS[which].g;
  const free = show === "ways" || show === "pass";
  const set = (change: Partial<Pair>) => {
    const next = { ...v, ...change };
    own.set({ v: { ...next, now: look(next.h, next.k, next.now) } });
  };
  const put = (name: "h" | "k" | "l", y: number) => set({ [name]: free ? (v[name].includes(y) ? v[name].filter((z) => z !== y) : sorted([...v[name], y])) : touch(g, v[name], y) });
  const subs = isSubgroup(g, h) && isSubgroup(g, k);
  const hk = products(g, h, k);
  const all_ = { ...v, g };
  const p = h.length && k.length ? g.t[now[0]][now[1]] : -1;
  const kh = products(g, k, h);
  const field = (one: (y: number) => { look: Look; ring?: boolean; on?: () => void; label?: string }, pieces: number[][], label: string, off?: (piece: number[]) => boolean) => (
    <Pieces all={pieces} label={label} under={KEY[show]} off={off}>
      {(y) => <El key={y} g={g} x={y} {...one(y)} />}
    </Pieces>
  );
  return (
    <Raised>
      <Choose names={GROUPS.map((q) => q.name)} at={which} on={(i) => own.set({ v: start(i) })} label="Which group" />
      <PickSet g={g} name="H" set={h} look="on" on={(y) => put("h", y)} />
      <PickSet g={g} name="K" set={k} look="warm" on={(y) => put("k", y)} />
      {show === "third" && <PickSet g={g} name="L" set={l} look="soft" on={(y) => put("l", y)} />}
      <p className="cels__fill lab">
        {free || !subs ? (
          subs ? (
            "Any elements may be put in and taken out. These two are subgroups."
          ) : (
            <button type="button" className="btn" onClick={() => set({ h: generated(g, h), k: generated(g, k) })}>
              Fill both up to subgroups
            </button>
          )
        ) : (
          "An element that you touch comes in with all that it generates. One that is in begins a new subgroup."
        )}
      </p>
      {!free && !subs ? (
        <p className="big">Your sets are not both subgroups, and this part is about subgroups.</p>
      ) : (
        <div className="duo">
          {show === "ways" || show === "pass" ? (
            <div className="ctable" style={{ "--n": Math.max(1, k.length) } as CSSProperties}>
              <i>{g.sum ? "+" : ""}</i>
              {k.map((b) => (
                <i key={b}>{tight(g, b)}</i>
              ))}
              {h.map((a) => [
                <i key={`r${a}`}>{tight(g, a)}</i>,
                ...k.map((b) => <El key={`${a},${b}`} g={g} x={g.t[a][b]} look={g.t[a][b] === p ? "on" : undefined} ring={a === now[0] && b === now[1]} label={`${beside(g, a, b)} is ${g.names[g.t[a][b]]}`} on={() => set({ now: [a, b] })} />),
              ])}
            </div>
          ) : show === "slabs" ? (
            field((y) => ({ look: hk.includes(y) ? "warm" : "out", ring: h.includes(y) }), leftCosets(g, k), "The group, cut into cosets of K", (q) => !hk.includes(q[0]))
          ) : show === "orders" ? (
            field((y) => ({ look: hk.includes(y) ? (kh.includes(y) ? "on" : "soft") : kh.includes(y) ? "warm" : "out" }), [meet(hk, kh), hk.filter((y) => !kh.includes(y)), kh.filter((y) => !hk.includes(y)), all(g).filter((y) => !hk.includes(y) && !kh.includes(y))].filter((q) => q.length), "The group, by what lies in HK and in KH", (q) => !hk.includes(q[0]) && !kh.includes(q[0]))
          ) : show === "middle" ? (
            field((y) => ({ look: middle(g, h, x, k).includes(y) ? "soft" : undefined, ring: y === x, on: () => set({ x: y }), label: `Put ${g.names[y]} in the middle` }), doubleCosets(g, h, k), "The group, cut into double cosets")
          ) : (
            field((y) => ({ look: hk.includes(y) && l.includes(y) ? (products(g, h, meet(k, l)).includes(y) ? "on" : "warm") : products(g, h, meet(k, l)).includes(y) ? "soft" : "out", ring: l.includes(y) }), [all(g)], "The group, with the two sides of the law")
          )}
          <div className="duo__say" aria-live="polite" style={{ "--say": SAY[show] } as CSSProperties}>
            {show === "ways" ? <Ways {...all_} /> : show === "pass" ? <Pass {...all_} set={set} /> : show === "slabs" ? <Slabs {...all_} /> : show === "orders" ? <Orders {...all_} /> : show === "middle" ? <Middle {...all_} /> : <Third {...all_} />}
          </div>
        </div>
      )}
    </Raised>
  );
}
