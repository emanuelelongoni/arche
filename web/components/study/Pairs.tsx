"use client";

import { useMemo, useState } from "react";

type Perm = number[];
interface Group {
  name: string;
  sign: string;
  size: number;
  parts: { name: string; items: string[] }[];
  times(a: string, b: string): string;
  /** To show the elements of a set of products in a settled order. */
  order(a: string): number;
}

/** Permutations of 1 to n written in cycles; the right-hand factor acts first. */
const cycles = (p: Perm): string => {
  const seen = new Set<number>();
  let out = "";
  p.forEach((_, i) => {
    if (seen.has(i)) return;
    const c: number[] = [];
    for (let j = i; !seen.has(j); j = p[j]) seen.add(j), c.push(j + 1);
    if (c.length > 1) out += `(${c.join(" ")})`;
  });
  return out || "e";
};
const perm = (s: string, n: number): Perm => {
  const p = Array.from({ length: n }, (_, i) => i);
  for (const c of s.matchAll(/\(([^)]+)\)/g)) {
    const v = c[1].split(" ").map((x) => Number(x) - 1);
    v.forEach((x, i) => (p[x] = v[(i + 1) % v.length]));
  }
  return p;
};
const symmetric = (n: number, parts: Group["parts"], size: number, name: string): Group => ({
  name,
  sign: "",
  size,
  parts,
  times: (a, b) => {
    const [p, q] = [perm(a, n), perm(b, n)];
    return cycles(q.map((x) => p[x]));
  },
  order: (a) => perm(a, n).reduce((s, x) => s * n + x, 0),
});
const multiples = (d: number, n: number) => Array.from({ length: n / d }, (_, i) => String(i * d));

const GROUPS: Record<string, Group> = {
  s3: symmetric(3, [
    { name: "{e, (1 2)}", items: ["e", "(1 2)"] },
    { name: "{e, (2 3)}", items: ["e", "(2 3)"] },
    { name: "{e, (1 2 3), (1 3 2)}", items: ["e", "(1 2 3)", "(1 3 2)"] },
  ], 6, "S₃"),
  a4: symmetric(4, [
    { name: "the four-group V", items: ["e", "(1 2)(3 4)", "(1 3)(2 4)", "(1 4)(2 3)"] },
    { name: "⟨(1 2 3)⟩", items: ["e", "(1 2 3)", "(1 3 2)"] },
    { name: "⟨(1 2 4)⟩", items: ["e", "(1 2 4)", "(1 4 2)"] },
    { name: "⟨(1 2)(3 4)⟩", items: ["e", "(1 2)(3 4)"] },
  ], 12, "A₄"),
  z12: {
    name: "ℤ/12",
    sign: "+",
    size: 12,
    parts: [
      { name: "⟨2⟩", items: multiples(2, 12) },
      { name: "⟨3⟩", items: multiples(3, 12) },
      { name: "⟨4⟩", items: multiples(4, 12) },
      { name: "⟨6⟩", items: multiples(6, 12) },
      { name: "{0, 1, 2}, not a subgroup", items: ["0", "1", "2"] },
    ],
    times: (a, b) => String((Number(a) + Number(b)) % 12),
    order: Number,
  },
};
export interface PairsState {
  group: string;
  h: number;
  k: number;
}
export const PAIRS: PairsState = { group: "z12", h: 0, k: 1 };

/** All the products of an element of H and one of K, and which of them agree. */
export function Pairs({ state, onChange }: { state?: Partial<PairsState>; onChange?: (s: PairsState) => void }) {
  const [own, setOwn] = useState<PairsState>({ ...PAIRS, ...state });
  const [pick, setPick] = useState<string | null>(null);
  const [over, setOver] = useState<string | null>(null);
  const set = (s: PairsState) => (setOwn(s), setPick(null), setOver(null), onChange?.(s));
  const g = GROUPS[own.group];
  const [H, K] = [g.parts[own.h], g.parts[own.k]];
  const { table, counts } = useMemo(() => {
    const table = H.items.map((h) => K.items.map((k) => g.times(h, k)));
    const counts = new Map<string, number>();
    for (const x of table.flat()) counts.set(x, (counts.get(x) ?? 0) + 1);
    return { table, counts: [...counts].sort((a, b) => g.order(a[0]) - g.order(b[0])) };
  }, [g, H, K]);
  const lit = over ?? pick ?? table[0][0];
  const even = new Set(counts.map((c) => c[1])).size === 1;
  const both = H.items.filter((x) => K.items.includes(x)).length;
  const HK = g.sign ? "H + K" : "HK";
  const choose = (label: string, at: number, go: (i: number) => void) => (
    <label>
      <i>{label}</i>
      <select value={at} onChange={(e) => go(Number(e.target.value))}>
        {g.parts.map((p, i) => (
          <option key={p.name} value={i}>
            {p.name}
          </option>
        ))}
      </select>
    </label>
  );
  return (
    <div className="pairs" data-study="">
      <div className="pairs__set">
        <label>
          in
          <select value={own.group} onChange={(e) => set({ group: e.target.value, h: 0, k: 1 })}>
            {Object.entries(GROUPS).map(([key, x]) => (
              <option key={key} value={key}>
                {x.name}
              </option>
            ))}
          </select>
        </label>
        {choose("H", own.h, (h) => set({ ...own, h }))}
        {choose("K", own.k, (k) => set({ ...own, k }))}
      </div>
      <div className="pairs__grid" style={{ gridTemplateColumns: `auto repeat(${K.items.length}, minmax(0, 1fr))` }} onPointerLeave={() => setOver(null)}>
        <span className="pairs__corner">{g.sign || "·"}</span>
        {K.items.map((k) => (
          <span key={k} className="pairs__side">
            {k}
          </span>
        ))}
        {table.map((row, i) => [
          <span key={H.items[i]} className="pairs__side">
            {H.items[i]}
          </span>,
          ...row.map((x, j) => (
            <button key={`${i} ${j}`} type="button" aria-label={`${H.items[i]} ${g.sign || "times"} ${K.items[j]} is ${x}`} aria-pressed={x === lit} onPointerEnter={(e) => e.pointerType === "mouse" && setOver(x)} onFocus={() => setOver(null)} onClick={() => setPick(x)}>
              {x}
            </button>
          )),
        ])}
      </div>
      <div className="pairs__tally" aria-label={`How often each element of ${HK} occurs`}>
        {counts.map(([x, n]) => (
          <button key={x} type="button" aria-pressed={x === lit} onPointerEnter={(e) => e.pointerType === "mouse" && setOver(x)} onPointerLeave={() => setOver(null)} onClick={() => setPick(x)}>
            <span aria-hidden="true">
              {Array.from({ length: n }, (_, i) => (
                <i key={i} />
              ))}
            </span>
            {x}
          </button>
        ))}
      </div>
      <p className="pairs__say" aria-live="polite">
        {`${H.items.length * K.items.length} pairs, ${counts.length} elements in ${HK}. `}
        {even ? `Each is written ${counts[0][1] === 1 ? "once" : counts[0][1] === 2 ? "twice" : `${counts[0][1]} times`}, and ` : "They are not written equally often, and "}
        <i>H</i> ∩ <i>K</i> has {both} {both === 1 ? "element" : "elements"}.
      </p>
    </div>
  );
}
