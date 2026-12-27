"use client";

import { Choose, Scrub, kept } from "../kit";
import { S3, gcd, order, residues, size, units, upTo } from "./groups";
import { Arrow, Disc } from "./parts";
import { count } from "./said";
import { laid, parts } from "./walks";
import "./own-circles.css";

/** What the reader multiplies: `kind` is multiplying modulo n, adding modulo n, or permutations. `g` is a name. */
const own = kept<{ kind: number; n: number; g: string }>({ kind: 0, n: 15, g: "2" });
const KINDS = ["multiplying", "adding", "permutations of 1, 2, 3"];
const START = [
  { kind: 0, n: 15, g: "2" },
  { kind: 1, n: 12, g: "8" },
  { kind: 2, n: 15, g: "(1 2 3)" },
];
const [GAP, W, HIGH] = [56, 470, 380];

/** Arrows x ↦ f(x) on named things, each circle by itself, in rows. The one that holds `from` is dark. */
function Arrows({ f, names, now, pick }: { f: number[]; names: string[]; now: number; pick: (i: number) => void }) {
  const at = new Map<number, [number, number]>();
  let [x, y, row, wide] = [0, 0, 0, 0];
  const boxes = parts(f).map((p) => {
    const places = laid(f, p, GAP);
    const all = [...places.values()];
    const [l, r, t, b] = [Math.min(...all.map((q) => q[0])), Math.max(...all.map((q) => q[0])), Math.min(...all.map((q) => q[1])), Math.max(...all.map((q) => q[1]))];
    return { places, l, t, w: r - l + 48, h: b - t + 48 };
  });
  const most = Math.max(W, ...boxes.map((b) => b.w));
  for (const { places, l, t, w, h } of boxes) {
    if (x + w > most + 1) [x, y, row] = [0, y + row, 0];
    for (const [k, [u, v]] of places) at.set(k, [x + u - l + 24, y + v - t + 24]);
    [x, row, wide] = [x + w, Math.max(row, h), Math.max(wide, x + w)];
  }
  const home = parts(f).find((p) => p.circle.includes(now) || p.tail.includes(now));
  const mine = new Set([...(home?.circle ?? []), ...(home?.tail ?? [])]);
  return (
    <svg viewBox={`${(wide - most) / 2} ${Math.min(0, (y + row - HIGH) / 2)} ${most} ${Math.max(HIGH, y + row)}`} className="art art--square elements circles" role="group" aria-label={names.map((n, i) => `${n} goes to ${names[f[i]]}`).join(", ")}>
      {f.map((v, i) => (v === i ? null : <Arrow key={i} from={at.get(i)!} to={at.get(v)!} look={mine.has(i) ? "on" : undefined} head={f[v] !== i} />))}
      {names.map((n, i) => (
        <Disc key={i} x={at.get(i)![0]} y={at.get(i)![1]} name={n} look={i === 0 && names[0] !== "0" ? "soft" : mine.has(i) ? "on" : undefined} now={i === now} label={n} pick={() => pick(i)} />
      ))}
    </svg>
  );
}

/** The circles of multiplication by one element (`group`), or the arrows for all residues, where tails appear (`all`). */
export default function OwnCircles({ show = "group" }: { show?: "group" | "all" }) {
  const { kind, n, g } = own.use();
  if (show === "all") return <All />;
  const G = kind === 0 ? units(n) : kind === 1 ? residues(n) : S3;
  const at = Math.max(0, G.names.indexOf(g));
  const f = upTo(size(G)).map((x) => G.times(at, x));
  const l = order(G, at);
  const c = size(G) / l;
  const name = G.names[at];
  return (
    <>
      <Choose names={KINDS} at={kind} on={(i) => own.set(START[i])} label="Which group" />
      <p>
        {kind === 2 ? "The six permutations" : "The residues modulo "}
        {kind < 2 && <Scrub value={n} min={1} max={24} label="The modulus" on={(v) => own.set({ n: v })} />}
        {kind === 0 && ", only those that have no common divisor with it except 1"}
        . Touch the one {kind === 1 ? "that is to be added" : "by which all are to be multiplied from the left"}.
      </p>
      <div className="duo">
        <Arrows f={f} names={G.names.map((x) => (kind === 2 ? x.replaceAll(" ", "") : x))} now={at} pick={(i) => own.set({ g: G.names[i] })} />
        <div className="duo__say" aria-live="polite" style={{ "--say": "12em" } as React.CSSProperties}>
          <p className="lab">{kind === 1 ? `x goes to x + ${name}` : `x goes to ${name} · x`}</p>
          <p className="big">
            {count(c, "circle")} {c === 1 ? "with" : "of"} {l}: {size(G)} = {c} · {l}.
          </p>
          <p>
            {at === 0
              ? `Nothing moves. ${name} is the identity and has order 1, so each element is a circle by itself.`
              : `${name} has order ${l}, and the walk from any other place comes back after ${l} steps too.`}{" "}
            {c === 1 && at > 0 && "One circle holds the whole group: it is cyclic."}
          </p>
        </div>
      </div>
    </>
  );
}

/** Which residues x go to gx, when nothing asks g to have an inverse. */
const wild = kept({ n: 12, g: 2 });
function All() {
  const { n, g } = wild.use();
  const f = upTo(n).map((x) => (g * x) % n);
  const all = parts(f);
  const d = gcd(g, n);
  const tails = all.reduce((s, p) => s + p.tail.length, 0);
  const lengths = [...new Set(all.map((p) => p.circle.length))].sort((a, b) => a - b);
  const [u, v] = [upTo(n).find((x) => f[x] === f[0] && x > 0), 0];
  return (
    <>
      <p>
        All residues modulo <Scrub value={n} min={1} max={20} label="The modulus" on={(m) => wild.set({ n: m, g: Math.min(g, m - 1) })} />, also those without an inverse. Each goes to its product with <b>{g}</b>. Touch another one to multiply by it.
      </p>
      <div className="duo">
        <Arrows f={f} names={upTo(n).map(String)} now={g} pick={(i) => wild.set({ g: i })} />
        <div className="duo__say" aria-live="polite" style={{ "--say": "14em" } as React.CSSProperties}>
          <p className="big">{tails ? `${count(tails, "residue")} never ${tails === 1 ? "comes" : "come"} back.` : "No walk has a tail."}</p>
          <p>
            {tails
              ? `Both ${v} and ${u} go to 0, because ${g} · ${u} = ${g * u!}. So one cannot cancel ${g}. It has no inverse modulo ${n}: ${d} divides both.`
              : n === 1
                ? "There is only one residue."
                : `${g} has the inverse ${upTo(n).find((x) => (x * g) % n === 1 % n)} modulo ${n}, and each arrow can be walked back.`}
          </p>
          <p>{lengths.length > 1 ? `The circles have the lengths ${lengths.join(" and ")}. ${tails ? "" : "They need not be equal here, for the residues with multiplication are no group: 0 is among them."}` : tails ? `${all.length === 1 ? "The only circle has" : "The circles have"} the length ${lengths[0]}.` : n > 1 ? "Here all circles are equally long." : ""}</p>
        </div>
      </div>
    </>
  );
}
