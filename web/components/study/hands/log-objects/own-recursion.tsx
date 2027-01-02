"use client";

import { useState } from "react";
import { Press } from "../alg-shared/press";
import { Choose, Scrub } from "../kit";
import { RULES, forks, leaves, run, turn, type Tree } from "./trees";
import "../alg-shared/small.css";

type Spot = { at: string; x: number; y: number; t: Tree; up?: [number, number] };
const spots = (t: Tree, at = "", x = 200, up?: [number, number]): Spot[] => {
  const y = 262 - at.length * 58;
  const w = 100 / 2 ** at.length;
  return [{ at, x, y, t, up }, ...(t ? [...spots(t[0], `${at}0`, x - w, [x, y]), ...spots(t[1], `${at}1`, x + w, [x, y])] : [])];
};

/** The reader grows a tree and says what to answer at a leaf and at a fork. The answers rise from the leaves to the root. */
export default function OwnRecursion() {
  const [t, grow] = useState<Tree>([[null, [null, null]], null]);
  const [a, setA] = useState(1);
  const [r, setR] = useState(2);
  const [l, f] = [leaves(t), forks(t)];
  const names = r === 0 && a === 1 ? "This function counts the leaves." : r === 1 && a === 0 ? "This function counts the forks." : r === 2 && a === 0 ? "This function counts how many forks can stand above each other." : r === 2 && a === 1 ? "This function counts the levels of the tree." : r === 1 && a === 1 ? "This function counts all nodes." : r === 0 && a === 0 ? "This function is 0 on every tree." : "";
  return (
    <>
      <p>
        Grow a tree: press a leaf, and it becomes a fork; press a fork, and it is cut back to a leaf. For a leaf the answer shall be <Scrub value={a} min={0} max={3} label="The answer for a leaf" on={setA} />, and for a fork take the answers for its two branches and
      </p>
      <Choose names={RULES.map((x) => x.name)} at={r} on={setR} label="The answer for a fork" />
      <div className="duo duo--even">
        <svg viewBox="0 0 400 290" className="art art--square" role="group" aria-label="A tree with its root at the bottom" style={{ maxWidth: 480, margin: "0 auto" }}>
          {spots(t).map((s) => s.up && <path key={s.at} className="axis" d={`M${s.x} ${s.y}L${s.up[0]} ${s.up[1]}`} />)}
          {spots(t).map((s) => (
            <Press key={s.at} x={s.x} y={s.y} label={`${s.t ? "Fork" : "Leaf"} ${s.at.replaceAll("0", "left ").replaceAll("1", "right ") || "at the root"}, answer ${run(s.t, a, r)}`} on={() => (s.t || s.at.length < 4) && grow(turn(t, s.at))}>
              <circle r={s.at.length > 3 ? 11.5 : 15} fill={s.t ? "var(--air-2)" : "var(--canopy)"} stroke="var(--canopy)" strokeWidth={1.4} />
              <text style={{ fill: s.t ? "var(--ink)" : "#fff", fontWeight: 600, fontSize: s.at.length > 3 ? 13 : 16 }}>{run(s.t, a, r)}</text>
            </Press>
          ))}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as React.CSSProperties}>
          <p className="big">The answer for the whole tree is {run(t, a, r)}.</p>
          <p>
            {names} {r === 0 && a === 1 ? "" : "Every tree gets an answer, for whoever has answered at the branches can answer at the fork."}
          </p>
          <p>
            Your tree has {l} {l === 1 ? "leaf" : "leaves"} and {f} {f === 1 ? "fork" : "forks"}.
          </p>
        </div>
      </div>
    </>
  );
}
