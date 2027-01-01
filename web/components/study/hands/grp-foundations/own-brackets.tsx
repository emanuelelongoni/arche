"use client";

import { useState, type KeyboardEvent } from "react";
import { Scrub } from "../kit";
import { move, nodes, subtract, ways, written, type Tree } from "./brackets";
import { count } from "./said";
import "./own-brackets.css";

const LETTERS = "abcdef";
const NUMBERS = [40, 19, 11, 6, 3, 1];
const letter = (i: number) => LETTERS[i];
const [W, LOW] = [420, 262];
const START = { n: 5, way: 12 };

/** Some brackets for up to six factors. The reader uses the law for three factors, one place at a time, until nothing is left to move. */
export default function OwnBrackets() {
  const [{ n, way }, choose] = useState(START);
  const [walk, set] = useState<{ tree: Tree; said: string }[]>([]);
  const all = ways(n);
  const tree = walk.at(-1)?.tree ?? all[way];
  const from = (m: number, w: number) => {
    choose({ n: m, way: w });
    set([]);
  };
  const use = (at: number) => {
    const m = move(tree, at)!;
    const name = (t: Tree) => written(t, letter);
    set([...walk, { tree: m.tree, said: `Here x = ${name(m.x)}, y = ${name(m.y)} and z = ${name(m.z)}.` }]);
  };
  const products = nodes(tree);
  const open = products.filter((p) => p.open).length;
  const step = W / Math.max(n, 3);
  const x = (i: number) => W / 2 + (i - (n - 1) / 2) * step;
  const high = (size: number) => LOW - (size - 1) * (n > 4 ? 42 : 56);
  const place = (part: number): [number, number] => (part < 0 ? [x(-1 - part), LOW] : [x(part) + step / 2, high(products.find((p) => p.at === part)!.size)]);
  const [was, is] = [subtract(all[way], NUMBERS), subtract(tree, NUMBERS)];
  const key = (at: number) => (e: KeyboardEvent) => {
    if (e.key !== "Enter" && e.key !== " ") return;
    e.preventDefault();
    use(at);
  };
  return (
    <>
      <p>
        A product of <Scrub value={n} min={2} max={6} px={26} label="Number of factors" on={(m) => from(m, ways(m).length - 1)} /> factors, with the brackets of way <Scrub value={way + 1} min={1} max={all.length} px={12} label="Which way to put the brackets" on={(w) => from(n, w - 1)} /> of {all.length}. Touch a filled dot: there stands a product <i>x</i>(<i>yz</i>), and the law makes it (<i>xy</i>)<i>z</i>.
      </p>
      <div className="duo">
        <svg viewBox={`0 0 ${W} 300`} className="art art--square brackets" role="group" aria-label={`The product ${written(tree, letter)}`}>
          {products.map((p) =>
            p.parts.map((q, i) => {
              const [[u, v], [s, t]] = [place(p.at), place(q)];
              return <path key={`${p.at},${i}`} className="brackets__line" d={`M${u} ${v}L${s} ${t - (q < 0 ? 4 : 0)}`} />;
            }),
          )}
          {products.map((p) => (
            <g key={p.at} transform={`translate(${place(p.at).join(" ")})`} className="brackets__dot" data-open={p.open || undefined} {...(p.open && { role: "button", tabIndex: 0, "aria-label": `Use the law at the product between ${letter(p.at)} and ${letter(p.at + 1)}`, onClick: () => use(p.at), onKeyDown: key(p.at) })}>
              <circle r={21} className="hit" />
              <circle r={p.open ? 11 : 5} />
            </g>
          ))}
          {Array.from({ length: n }, (_, i) => (
            <text key={i} x={x(i)} y={LOW + 24} className="cap">
              {letter(i)}
            </text>
          ))}
        </svg>
        <div>
          <div className="duo__say" aria-live="polite" style={{ "--say": "13.5em" } as React.CSSProperties}>
            <p className="big">{written(tree, letter)}</p>
            <p>
              {walk.length > 0 && `${walk.at(-1)!.said} `}
              {open ? `The law can be used at ${count(open, "dot")}.` : `No dot is left to touch: one multiplies from the left. This is the goal L${walk.length ? `, after ${count(walk.length, "step")}` : ""}.`}
              {!open && walk.length > 1 && " Go back and touch the dots in another order. Where do you end?"}
            </p>
            <p>
              Now put minus signs between {NUMBERS.slice(0, n).join(", ")}. With these brackets one gets {is}
              {walk.length > 0 && (is === was ? `, as at the beginning` : `, and at the beginning it was ${was}`)}.{walk.length > 0 && is !== was && " For subtraction there is no such law, and to move a bracket changes the result."}
            </p>
          </div>
          <p className="hands__acts">
            <button type="button" className="btn" disabled={!walk.length} onClick={() => set(walk.slice(0, -1))}>
              One step back
            </button>
          </p>
        </div>
      </div>
    </>
  );
}
