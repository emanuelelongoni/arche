"use client";

import { useState, type CSSProperties } from "react";
import { cut, ideal, leaves, name, pieces, same, type Cut, type Mono } from "./ideals";
import "./noether.css";

const CHOICE: Mono[] = [[1, 1, 0], [1, 0, 1], [0, 1, 1], [1, 1, 1], [2, 1, 0], [0, 2, 1], [1, 0, 2], [0, 0, 2]];
const FORM = ["the whole space", "a plane", "a line", "the origin"];
const zeros = (l: readonly Mono[]) => (l.length ? `${FORM[l.length]}, where ${l.map((m) => name(m)).join(" = ")} = 0` : FORM[0]);

function Tree({ c, extras }: { c: Cut; extras: Mono[][] }) {
  if (!c.parts.length) {
    const extra = extras.includes(c.gens);
    return (
      <li>
        <span className="rn-leaf" data-extra={extra || undefined}>
          {ideal(c.gens)}
        </span>
        {extra && " is not needed"}
      </li>
    );
  }
  return (
    <li>
      {ideal(c.gens)}, cut at {name(c.by![0])} · {name(c.by![1])}
      <ul className="rn-tree">
        {c.parts.map((p, i) => (
          <Tree key={i} c={p} extras={extras} />
        ))}
      </ul>
    </li>
  );
}

/** Up to three products that shall be 0, and the tree of cuts down to prime ideals. */
export default function Cuts() {
  const [on, set] = useState([0, 1]);
  const tree = cut(on.map((i) => CHOICE[i]));
  const all = leaves(tree);
  const good = pieces(all);
  const extras = all.filter((l, i) => !good.some((g) => same(g, l)) || all.findIndex((m) => same(m, l)) !== i);
  return (
    <>
      <p>Which products shall be 0? Take up to three.</p>
      <div className="rn-list" role="group" aria-label="Products that are 0">
        {CHOICE.map((m, i) => (
          <button key={i} type="button" aria-pressed={on.includes(i)} disabled={!on.includes(i) && on.length === 3} onClick={() => set(on.includes(i) ? on.filter((v) => v !== i) : [...on, i])}>
            <i>{name(m)}</i>
          </button>
        ))}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "22em" } as CSSProperties}>
        <ul className="rn-tree">
          <Tree c={tree} extras={extras} />
        </ul>
        <p className="big">
          {all.length === 1 ? "Nothing to cut" : `${all.length} leaves`}, and {good.length === 1 ? "one piece" : `${good.length} pieces`}.
        </p>
        <p>{good.map((g) => zeros(g)).join("; ")}.</p>
      </div>
    </>
  );
}
