"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { cycles, generated, same, still, value, type Perm } from "./groups";
import "./presentations.css";

const LISTS = [
  { name: "b² = e,  bab⁻¹ = a²", rules: [["bb", "", "b²", "e"], ["baB", "aa", "bab⁻¹", "a²"]], sizes: [1, 2, 6], why: "" },
  { name: "a² = e,  b³ = e,  (ab)³ = e", rules: [["aa", "", "a²", "e"], ["bbb", "", "b³", "e"], ["ababab", "", "(ab)³", "e"]], sizes: [1, 3, 12], why: " If a = e, the image has 1 or 3 elements. If a ≠ e, then b ≠ e, so b is a cycle of three points. As b and ab are even, a is a double exchange. The point that b leaves in its place has a partner in a. Conjugating a by b and by b² moves this partner round the cycle of b. So a and the two results are all three double exchanges. With e they form a subgroup of four elements, and its products with e, b and b² are the whole image." },
];
const X = (i: number) => 40 + 60 * i;

function Strands({ name, p, on, kind }: { name: string; p: Perm; on: (q: Perm) => void; kind: string }) {
  const [held, setHeld] = useState<number | null>(null);
  const press = (y: number) => {
    if (held === null) return setHeld(y);
    if (held !== y) on(p.map((v) => (v === y ? held : v === held ? y : v)));
    setHeld(null);
  };
  return (
    <figure>
      <svg viewBox="0 0 260 150" className="art rules" role="group" aria-label={`The permutation ${name} = ${cycles(p)}. Press two of the lower points to exchange them.`}>
        {p.map((y, x) => (
          <g key={x}>
            <path className={`way ${kind}`} d={`M${X(x)} 34C${X(x)} 74 ${X(y)} 74 ${X(y)} 112`} />
            <text x={X(x)} y={18} textAnchor="middle">{x + 1}</text>
          </g>
        ))}
        {p.map((_, y) => (
          <g key={y} role="button" tabIndex={0} className="tap" aria-label={`Lower point ${y + 1} of ${name}`} aria-pressed={held === y} onClick={() => press(y)} onKeyDown={(e) => (e.key === "Enter" || e.key === " ") && (e.preventDefault(), press(y))}>
            <rect x={X(y) - 28} y={92} width={56} height={56} fill="transparent" />
            <circle className={held === y ? "dot dot--b" : "dot dot--open"} cx={X(y)} cy={114} r={held === y ? 9 : 7} />
            <text x={X(y)} y={144} textAnchor="middle">{y + 1}</text>
          </g>
        ))}
      </svg>
      <figcaption>
        <i>{name}</i> = {cycles(p)}
      </figcaption>
    </figure>
  );
}

/** The reader chooses the images of a and b in S₄, and sees which rules hold. */
export default function Solutions() {
  const [list, setList] = useState(0);
  const [a, setA] = useState<Perm>([1, 0, 2, 3]);
  const [b, setB] = useState<Perm>([0, 2, 1, 3]);
  const [found, setFound] = useState<number[][]>([[], []]);
  const { rules, sizes, why } = LISTS[list];
  const test = (p: Perm, q: Perm, l = list) => LISTS[l].rules.map(([v, w]) => same(value(v, { a: p, b: q }), w ? value(w, { a: p, b: q }) : still(4)));
  const set = (p: Perm, q: Perm, l = list) => {
    setA(p);
    setB(q);
    setList(l);
    if (test(p, q, l).every(Boolean)) {
      const n = generated([p, q]).length;
      setFound((f) => f.map((s, i) => (i === l && !s.includes(n) ? [...s, n].sort((x, y) => x - y) : s)));
    }
  };
  const ok = test(a, b);
  const good = ok.every(Boolean);
  const n = generated([a, b]).length;
  return (
    <>
      <p>
        Send <i>a</i> and <i>b</i> to permutations of four points. Press two of the lower points to exchange them.
      </p>
      <Choose names={LISTS.map((l) => l.name)} at={list} on={(l) => set(a, b, l)} label="The rules" />
      <div className="strands">
        <Strands name="a" p={a} on={(p) => set(p, b)} kind="" />
        <Strands name="b" p={b} on={(q) => set(a, q)} kind="way--b" />
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "17em" } as React.CSSProperties}>
        <p>
          {rules.map(([v, w, l, r], i) => (
            <span key={l}>
              {l} is {cycles(value(v, { a, b }))}{w && <>, and {r} is {cycles(value(w, { a, b }))}</>}: the rule {ok[i] ? "holds" : "is broken"}.{" "}
            </span>
          ))}
        </p>
        <p className="big">{good ? `So there is a homomorphism. Its image has ${n} element${n > 1 ? "s" : ""}.` : "So no homomorphism sends the letters to these two."}</p>
        <p>
          {found[list].length === sizes.length
            ? `You have found images with ${sizes.slice(0, -1).join(", ")} and ${sizes[sizes.length - 1]} elements. Other sizes do not occur in this group.${why}`
            : found[list].length
              ? `Sizes found so far: ${found[list].join(", ")}. There are others.`
              : "Which sizes can the image have?"}
        </p>
      </div>
    </>
  );
}
