"use client";

import { useState, type ReactNode } from "react";
import { has, identity, permTex, permText, power, same, subgroups, symmetric, type Perm } from "../../lib/perms";

/** What a try came to, with a sentence in Markdown and LaTeX. */
export interface Tried {
  ok: boolean;
  say: string;
}
/** `set` is told null as long as there is nothing to test. */
type Maker = (p: { set: (t: Tried | null, given: unknown) => void; over: boolean }) => ReactNode;

const N = 12;
const listed = (S: number[]) => `\\lbrace ${S.join(", ")} \\rbrace`;
const isSubgroup = (S: number[]) => S.includes(0) && S.every((a) => S.every((b) => S.includes((a - b + N) % N)));

/** Numbers t for which the sets t + S cover ℤ/12 without overlapping, or null. All choices are tried. */
export function tiling(S: number[]): number[] | null {
  const go = (used: Set<number>, T: number[]): number[] | null => {
    if (used.size === N) return T;
    const x = identity(N).find((y) => !used.has(y))!;
    for (const s of S) {
      const t = (x - s + N) % N;
      const piece = S.map((y) => (y + t) % N);
      const r = piece.some((y) => used.has(y)) ? null : go(new Set([...used, ...piece]), [...T, t]);
      if (r) return r;
    }
    return null;
  };
  return go(new Set(), [])?.sort((a, b) => a - b) ?? null;
}

const tiles = (want: boolean) => (S: number[]): Tried | null => {
  if (S.length !== 3) return null;
  if (!S.includes(0)) return { ok: false, say: "Your set has to contain $0$." };
  const T = tiling(S);
  if (want && isSubgroup(S)) return { ok: false, say: `$${listed(S)}$ tiles, but it is a subgroup.` };
  if (want) return T ? { ok: true, say: `Move $${listed(S)}$ by $${T.join(", ")}$.` } : { ok: false, say: `No four translates of $${listed(S)}$ cover the group: all choices have been tried.` };
  return T ? { ok: false, say: `This one tiles: move it by $${T.join(", ")}$.` } : { ok: true, say: "All choices have been tried, and none works." };
};

function Clock({ test, set, over }: { test: (S: number[]) => Tried | null } & Parameters<Maker>[0]) {
  const [S, choose] = useState<number[]>([0]);
  const press = (x: number) => {
    const next = S.includes(x) ? S.filter((y) => y !== x) : [...S, x].sort((a, b) => a - b);
    choose(next);
    set(test(next), next);
  };
  return (
    <div className="drill__clock">
      {identity(N).map((x) => (
        <button key={x} type="button" aria-pressed={S.includes(x)} disabled={over} onClick={() => press(x)}>
          {x}
        </button>
      ))}
    </div>
  );
}

function Choose({ name, options, value, onChange, over }: { name: string; options: string[]; value: string; onChange: (v: string) => void; over: boolean }) {
  return (
    <label className="drill__row">
      <i>{name}</i>
      <select value={value} disabled={over} onChange={(e) => onChange(e.target.value)}>
        <option value="">…</option>
        {options.map((o, i) => (
          <option key={i} value={i}>
            {o}
          </option>
        ))}
      </select>
    </label>
  );
}

const S3 = symmetric(3);
const S4 = symmetric(4);
const PROPER = subgroups(S3).filter((H) => H.length > 1 && H.length < S3.length);

/** A subgroup of index 3 in S₃, and an element whose cube is outside it. */
function Cube({ set, over }: Parameters<Maker>[0]) {
  const [at, choose] = useState({ H: "", g: "" });
  const change = (part: Partial<typeof at>) => {
    const next = { ...at, ...part };
    choose(next);
    if (!next.H || !next.g) return set(null, null);
    const H = PROPER[Number(next.H)];
    const g = S3[Number(next.g)];
    const cube = power(g, 3);
    const given = { H: H.map(permText), g: permText(g) };
    if (S3.length / H.length !== 3) return set({ ok: false, say: `This subgroup has index $${S3.length / H.length}$.` }, given);
    set(has(H, cube) ? { ok: false, say: `$g^3 = ${permTex(cube)}$, and this is in $H$.` } : { ok: true, say: `$g^3 = ${permTex(cube)}$, and this is not in $H$.` }, given);
  };
  return (
    <>
      <Choose name="H" options={PROPER.map((H) => `{${H.map(permText).join(", ")}}`)} value={at.H} onChange={(H) => change({ H })} over={over} />
      <Choose name="g" options={S3.map(permText)} value={at.g} onChange={(g) => change({ g })} over={over} />
    </>
  );
}

/** An element of S₄ whose sixth power is not e. */
function Sixth({ set, over }: Parameters<Maker>[0]) {
  const [at, choose] = useState("");
  const change = (v: string) => {
    choose(v);
    if (!v) return set(null, null);
    const g: Perm = S4[Number(v)];
    const p = power(g, 6);
    set(same(p, identity(4)) ? { ok: false, say: "Here $g^6 = e$." } : { ok: true, say: `$g^6 = ${permTex(p)}$.` }, permText(g));
  };
  return <Choose name="g" options={S4.map(permText)} value={at} onChange={change} over={over} />;
}

/** The programs that test what a reader has made, by the name under `make` in a drill. */
export const MAKERS: Record<string, Maker> = {
  tile: (p) => <Clock {...p} test={tiles(true)} />,
  notile: (p) => <Clock {...p} test={tiles(false)} />,
  cube: (p) => <Cube {...p} />,
  power6: (p) => <Sixth {...p} />,
};
