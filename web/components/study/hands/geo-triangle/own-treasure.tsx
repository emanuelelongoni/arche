"use client";

import { useState } from "react";
import { Field } from "../geo-helly/field";
import { Choose } from "../kit";
import { clamp } from "../numbers";
import { mid, sub, turned, type P } from "./plane";
import { seen } from "./seen";
import "../geo-helly/helly.css";
import "../geo-conics/conics.css";
import "./triangle.css";

const v = seen(40, [0, -0.5]);
/** The gallows stay in this frame, so that both stakes and their middle stay in the picture for both letters. */
const [LEFT, RIGHT, LOW, HIGH] = [-2.5, 2.5, -3, 2];
const OAK: P = [-2, -0.5];
const PINE: P = [2, -0.5];

/** The letter from the island. */
export default function OwnTreasure() {
  const [g, put] = useState<P>([-0.5, -2.5]);
  const [k, choose] = useState(0);
  const [old, keep] = useState<P[]>([]);
  const s = turned(g, OAK, 90);
  const t = turned(g, PINE, k === 0 ? -90 : 90);
  const m = mid(s, t);
  const says =
    k === 0
      ? old.length
        ? "Another place for the gallows, other stakes, and the same treasure."
        : "Follow the letter: from the gallows G to each tree, turn, and walk as far again. Then take the middle."
      : old.length
        ? "Now the middle runs about with the gallows. Only the arrow from S to T always stays the same."
        : "With a right turn at both trees. Pull the gallows, and watch the middle.";
  const move = (to: P) => {
    const p: P = [clamp(to[0], LEFT, RIGHT), clamp(to[1], LOW, HIGH)];
    if (p[0] === g[0] && p[1] === g[1]) return;
    if (!old.some((q) => q[0] === g[0] && q[1] === g[1])) keep([...old.slice(-7), g]);
    put(p);
  };
  const dots: [string, P][] = Math.hypot(...sub(s, t)) < 1e-9 ? [["S = T", s]] : [["S", s], ["T", t]];
  return (
    <>
      <Choose names={["right at the oak, left at the pine", "right at both trees"]} at={k} on={(i) => { choose(i); keep([]); }} label="What the letter says" />
      <div className="duo duo--even">
        <Field v={v} points={[g]} names="G" step={0.5} move={(_, p) => move(p)} says="An island with two trees. The gallows can be moved.">
          <path className="hair hair--dash" style={{ opacity: 0.4 }} d={v.d([[LEFT, LOW], [RIGHT, LOW], [RIGHT, HIGH], [LEFT, HIGH]])} />
          <path className="hair" d={v.d([g, OAK, s], false)} />
          <path className="hair" d={v.d([g, PINE, t], false)} />
          <path className="hair hair--dash" d={v.d([s, t], false)} />
          {old.map((q, i) => { const a = mid(turned(q, OAK, 90), turned(q, PINE, k === 0 ? -90 : 90)); return <circle key={i} className="tick" style={{ opacity: 0.35 }} cx={v.x(a)} cy={v.y(a)} r={5} />; })}
          {([["oak", OAK], ["pine", PINE]] as [string, P][]).map(([n, p]) => (
            <g key={n}>
              <circle className="crumb" cx={v.x(p)} cy={v.y(p)} r={7} />
              <text className="mark" style={{ fontStyle: "normal", fontFamily: "var(--font-body)", fontSize: 15 }} x={v.x(p) + (n === "oak" ? -40 : 15)} y={v.y(p) + 5}>{n}</text>
            </g>
          ))}
          {dots.map(([n, p]) => (
            <g key={n}>
              <circle className="spot" cx={v.x(p)} cy={v.y(p)} r={5} />
              <text className="mark" x={v.x(p) + 9} y={v.y(p) - 7}>{n}</text>
            </g>
          ))}
          <path className="against" style={{ strokeWidth: 3.4 }} d={v.d([sub(m, [0.16, 0.16]), sub(m, [-0.16, -0.16])], false) + v.d([sub(m, [0.16, -0.16]), sub(m, [-0.16, 0.16])], false)} />
        </Field>
        <div className="duo__say" aria-live="polite">
          <p>{says}</p>
          <p>The gallows move in steps of one half within the dashed frame.</p>
        </div>
      </div>
    </>
  );
}
