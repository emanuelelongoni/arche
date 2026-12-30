"use client";

import { useMemo, useState, type CSSProperties } from "react";
import { Choose } from "../kit";
import { affine, cyc, generate, maximal, meet, subgroups, upToConjugation, type Group } from "./perm";
import "./solvable.css";

const V = [cyc(4, [1, 2], [3, 4]), cyc(4, [1, 3], [2, 4])];
const e4 = generate(4, []);
const CASES: { name: string; chain: () => Group[] }[] = [
  { name: "S₄", chain: () => [generate(4, [cyc(4, [1, 2]), cyc(4, [1, 2, 3, 4])]), generate(4, [...V, cyc(4, [1, 2, 3])]), generate(4, V), e4] },
  { name: "A₄", chain: () => [generate(4, [...V, cyc(4, [1, 2, 3])]), generate(4, V), e4] },
  { name: "The 20 maps modulo 5", chain: () => [affine(5, [2]), affine(5, [4]), affine(5, []), generate(5, [])] },
  { name: "The 42 maps modulo 7", chain: () => [affine(7, [3]), affine(7, [2]), affine(7, []), generate(7, [])] },
];

/** The layers of a solvable group, and the maximal subgroups, each of which misses one layer. */
export default function Layers() {
  const [c, choose] = useState(0);
  const [m, pick] = useState(0);
  const { chain, list } = useMemo(() => {
    const chain = CASES[c].chain();
    return { chain, list: upToConjugation(chain[0], maximal(chain[0], subgroups(chain[0]))).reverse() };
  }, [c]);
  const { h, count } = list[m];
  const size = chain.map((g) => g.all.length);
  const part = chain.map((g) => meet(g, h).all.length);
  const layers = chain.slice(1).map((_, i) => ({ full: size[i] / size[i + 1], here: part[i] / part[i + 1] }));
  const missed = layers.find((l) => l.here < l.full)!;
  return (
    <>
      <Choose names={CASES.map((v) => v.name)} at={c} on={(i) => (choose(i), pick(0))} label="Which group" />
      <p>Its maximal subgroups, up to conjugation. Choose one.</p>
      <div className="gs-list" role="group" aria-label="Maximal subgroups">
        {list.map((v, i) => (
          <button key={i} type="button" aria-pressed={i === m} onClick={() => pick(i)}>
            {v.h.all.length} elements, {v.count === 1 ? "one of them" : `${v.count} of them`}
          </button>
        ))}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as CSSProperties}>
        {layers.map((l, i) => (
          <div key={i} className="gs-row">
            <span>{i === 0 ? "Top layer" : i === layers.length - 1 ? "Bottom layer" : "Next layer"}</span>
            <div className="gs-list">
              {Array.from({ length: l.full }, (_, k) => (
                <span key={k} data-in={k < l.here || undefined} data-miss={k >= l.here || undefined}>
                  {k < l.here ? "✓" : "–"}
                </span>
              ))}
            </div>
          </div>
        ))}
        <p className="big">
          It misses the layer with {missed.full} elements, and its index is {size[0] / h.all.length}.
        </p>
        <p>{count === 1 ? "It is normal." : `It has ${count} conjugates, itself included.`}</p>
      </div>
    </>
  );
}
