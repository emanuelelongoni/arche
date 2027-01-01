"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { common, plug } from "./roots";
import { reduce } from "./words";
import { Word } from "./word";
import "./free.css";

const LONG = 8;
const ASK = [
  { r: "abAB", name: "uv = vu" },
  { r: "aaaBBBB", name: "u³ = v⁴" },
  { r: "aaBB", name: "u² = v²" },
  { r: "aabAbbb", name: "uuvu⁻¹vvv = e" },
];
const RAY = [18, 54, 90, 126, 162];

/** Two words of the reader, an equation, and the line or the two lines on which the words lie. */
export default function Lines() {
  const [words, write] = useState<[string, string]>(["ab", "ba"]);
  const [which, turn] = useState(0);
  const [k, ask] = useState(0);
  const [u, v] = words.map(reduce);
  const one = common(u, v);
  const left = plug(ASK[k].r, u, v);
  const reach = one ? Math.max(3, Math.abs(one.i), Math.abs(one.j)) : 3;
  const place = (ray: number, n: number) => {
    const t = (RAY[ray] * Math.PI) / 180;
    return [150 + (n * 122 * Math.cos(t)) / reach, 150 - (n * 122 * Math.sin(t)) / reach];
  };
  const pu = one ? place(1, one.i) : place(1, 2);
  const pv = one ? place(1, one.j) : place(3, 2);
  const same = one && one.i === one.j;
  const change = (w: string) => write(which ? [words[0], w] : [w, words[1]]);
  const mark = ([x, y]: number[], name: string, side: number) => (
    <g>
      <circle className="bunch__mark" cx={x} cy={y} r={7} />
      <text x={x + side} y={y + 20}>
        {name}
      </text>
    </g>
  );
  return (
    <>
      <Choose names={ASK.map((q) => q.name)} at={k} on={ask} label="Which equation" />
      <div className="duo">
        <svg viewBox="0 0 300 300" className="art art--square bunch" role="img" aria-label={one ? "The two words lie on one line" : "The two words lie on two lines, which meet only in e"}>
          {RAY.map((_, r) => {
            const [[x, y], [z, w]] = [place(r, -reach * 1.12), place(r, reach * 1.12)];
            return <path key={r} className={r === 1 || (r === 3 && !one) ? "bunch__line bunch__line--on" : "bunch__line"} d={`M${x} ${y}L${z} ${w}`} />;
          })}
          {one && one.t && Array.from({ length: 2 * reach + 1 }, (_, n) => place(1, n - reach)).map(([x, y], n) => <circle key={n} className="bunch__power" cx={x} cy={y} r={3.5} />)}
          <circle className="bunch__power" cx={150} cy={150} r={5} />
          {mark(pu, same ? "u = v" : "u", 16)}
          {!same && mark(pv, "v", one ? 16 : -18)}
        </svg>
        <div>
          <div className="choose" role="group" aria-label="Which word do you write">
            {["u", "v"].map((c, i) => (
              <button key={c} type="button" aria-pressed={which === i} onClick={() => turn(i)}>
                <i>{c}</i> = <Word w={words[i]} powers />
              </button>
            ))}
          </div>
          <div className="choose" role="group" aria-label="Go on with this word">
            {[..."aAbB"].map((c) => (
              <button key={c} type="button" disabled={words[which].length >= LONG} onClick={() => change(words[which] + c)}>
                <Word w={c} />
              </button>
            ))}
            <button type="button" onClick={() => change("")}>
              Empty
            </button>
          </div>
          <div className="duo__say" aria-live="polite" style={{ "--say": "14em" } as React.CSSProperties}>
            <p>The point in the middle, where the lines meet, is <i>e</i>.</p>
            <p>{left ? "The equation does not hold." : "The equation holds."} {left && <>If one brings everything to one side, {left.length > 14 ? `a word with ${left.length} letters is left.` : <><Word w={left} powers /> is left.</>}</>}</p>
            {one ? (
              <p>
                {one.t ? <>Both are powers of <i>t</i> = <Word w={one.t} powers />, namely <i>u</i> = <i>t</i><sup>{String(one.i).replace("-", "−")}</sup> and <i>v</i> = <i>t</i><sup>{String(one.j).replace("-", "−")}</sup>.</> : "Both words reduce to the empty word, so both are e."}
              </p>
            ) : (
              <p>The two words are not powers of one word. They lie on different lines.</p>
            )}
          </div>
        </div>
      </div>
    </>
  );
}
