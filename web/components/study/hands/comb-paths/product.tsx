"use client";

import { useState } from "react";
import { Scrub, kept } from "../kit";
import { Tap } from "../grp-permutations/draw";
import { round, upTo } from "../grp-permutations/perm";
import { type Cut, catalan, fan, flipped, period, product, triangles, turned } from "./cuts";
import "./paths.css";

const store = kept<{ n: number; c: Cut }>({ n: 4, c: [[0, 2], [2, 4]] });

/** A cut polygon that is a product. Its diagonals are exchanged, and further down it is turned. */
export default function Product({ show = "cut" }: { show?: "cut" | "turn" }) {
  const { n, c } = store.use();
  const [was, note] = useState<Cut | null>(null);
  const [steps, count] = useState(0);
  const N = n + 1;
  // The side from the corner n to the corner 0 lies at the bottom.
  const at = upTo(N).map((i) => {
    const t = Math.PI / 2 + Math.PI / N + (2 * Math.PI * i) / N;
    return [round(200 + 128 * Math.cos(t)), round(152 + 128 * Math.sin(t))];
  });
  const mid = (i: number, j: number, k = 0.5) => [round(at[i][0] * (1 - k) + at[j][0] * k), round(at[i][1] * (1 - k) + at[j][1] * k)];
  const out = (i: number, j: number) => {
    const [x, y] = mid(i, j);
    const r = Math.hypot(x - 200, y - 152);
    return [round(x + ((x - 200) / r) * 17), round(y + ((y - 152) / r) * 17)];
  };
  const ts = triangles(c, n);
  const heart = (t: number[]) => upTo(2).map((k) => round(t.reduce((s, i) => s + at[i][k], 0) / 3));
  const put = (d: Cut, m = n) => store.set({ n: m, c: d });
  const all = catalan(n - 1);
  const [text, before] = [product(c, n), was && product(was, n)];
  const [, k] = ts[0];
  const left = product(c, n, 0, k);
  const right = product(c, n, k, n);
  const round1 = period(c, n);
  return (
    <>
      <p>
        <Scrub value={n} min={3} max={7} px={28} label="How many letters" on={(v) => { note(null); count(0); put(fan(v), v); }} /> letters on the sides of a polygon with {N} corners.{" "}
        {show === "cut" ? "Press the dot on a diagonal: it goes, and the other diagonal of the same quadrilateral takes its place." : "Turn it. The letters stay on their places, and the bottom side is always the finished product."}
      </p>
      <div className="duo">
        <svg viewBox="0 0 400 300" className="art art--square rings cutting" role="group" aria-label={`A polygon with ${N} corners, cut into triangles: ${text}`}>
          <path className="cutting__last" d={`M${ts[0].map((i) => at[i].join(" ")).join("L")}Z`} />
          <path className="pway" d={`M${at.map((p) => p.join(" ")).join("L")}`} />
          <path className="pway cutting__side" d={`M${at[n].join(" ")}L${at[0].join(" ")}`} />
          {ts.slice(1).map((t) => {
            // The triangle on the other side of the edge t[0], t[2].
            const up = ts.find((s) => s !== t && s.includes(t[0]) && s.includes(t[2]))!;
            return <path key={t.join()} className="cutting__tree" d={`M${heart(up).join(" ")}L${heart(t).join(" ")}`} />;
          })}
          {ts.map((t) => (
            <circle key={t.join()} cx={heart(t)[0]} cy={heart(t)[1]} r={5} className="cutting__node" />
          ))}
          {c.map(([i, j]) => (
            <path key={`${i} ${j}`} className="pway pway--other" d={`M${at[i].join(" ")}L${at[j].join(" ")}`} />
          ))}
          {show === "cut" &&
            c.map(([i, j]) => {
              const [x, y] = mid(i, j);
              return (
                <Tap key={`${i} ${j}`} x={x} y={y} r={20} label={`The diagonal that makes ${product(c, n, i, j)}`} on={() => { note(c); put(flipped(c, n, [i, j])); }}>
                  <circle r={9} className="spot spot--other" />
                </Tap>
              );
            })}
          {upTo(n).map((i) => (
            <text key={i} x={out(i, i + 1)[0]} y={out(i, i + 1)[1] + 6}>{"abcdefgh"[i]}</text>
          ))}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "14em" } as React.CSSProperties}>
          <p className="big cutting__text">{text}</p>
          {show === "cut" ? (
            <>
              <p>
                The triangle at the bottom is the last multiplication: {left} times {right}.
              </p>
              <p>{before ? `Before it was ${before}. One pair of brackets has moved, and the result is the same.` : `The small points are the ${n - 1} multiplications, and the thin lines between them are the binary tree.`}</p>
              <p className="lab">One of {all} ways.</p>
            </>
          ) : (
            <>
              <p>
                {round1 === N
                  ? `It takes ${N} steps until you see the same cut again.`
                  : `This cut looks the same again after ${round1} steps, before the whole turn of ${N} steps is over.`}
              </p>
              <p>{n === 4 ? "With four letters one meets all five ways on the round." : `There are ${all} ways. On this round one meets ${round1 === all ? "all of them" : `${round1} of them`}.`}</p>
              <p className="hands__acts">
                <button type="button" className="btn btn--primary" onClick={() => { count(steps + 1); note(null); put(turned(c, n)); }}>Turn by one step</button>
                {steps > 0 && <span className="lab">{steps === 1 ? "one step" : `${steps} steps`}</span>}
              </p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
