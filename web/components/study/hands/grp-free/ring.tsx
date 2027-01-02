"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { PUZZLES, clashes, link, take, turned } from "./ring.ts";
import { Word } from "./word";
import "./free.css";

const LONG = 10;

/** Two words round two rings. Inverse neighbours are struck out, and the second ring can be turned. */
export default function Ring() {
  const [n, go] = useState(0);
  const [own, write] = useState<[string, string]>(PUZZLES[0]);
  const [rings, set] = useState<[string, string]>(PUZZLES[0]);
  const [which, turn] = useState(0);
  const [turns, count] = useState(0);
  const start = (p: [string, string]) => (write(p), set(p), count(0));
  const put = (i: number, w: string) => (set(i ? [rings[0], w] : [w, rings[1]]), count(0));
  const type = (w: string) => start(which ? [own[0], w] : [w, own[1]]);
  const free = n === PUZZLES.length;
  const open = rings.some((w) => clashes(w).length);
  const g = link(own[0], own[1]);
  const equal = rings[0] === rings[1];
  return (
    <>
      <Choose names={[...PUZZLES.map((_, i) => `Pair ${i + 1}`), "Your own"]} at={n} on={(i) => (go(i), i < PUZZLES.length && start(PUZZLES[i]))} label="Which two words" />
      {free && (
        <div className="choose" role="group" aria-label="Write the words">
          {["u", "v"].map((c, i) => (
            <button key={c} type="button" aria-pressed={which === i} onClick={() => turn(i)}>
              <i>{c}</i> = <Word w={own[i]} powers />
            </button>
          ))}
          {[..."aAbB"].map((c) => (
            <button key={c} type="button" disabled={own[which].length >= LONG} onClick={() => type(own[which] + c)}>
              <Word w={c} />
            </button>
          ))}
          <button type="button" onClick={() => type("")}>
            Empty
          </button>
        </div>
      )}
      <div className="beadrings">
        {rings.map((w, k) => {
          const bad = clashes(w);
          const at = (i: number, r = 84) => {
            const t = (2 * Math.PI * i) / Math.max(1, w.length);
            return [120 + r * Math.sin(t), 120 - r * Math.cos(t)];
          };
          return (
            <figure key={k} className="beadring">
              <svg viewBox="0 0 240 240" className="art beadring__art" role="group" aria-label={`The ring of ${k ? "v" : "u"}, ${w.length} beads`}>
                <circle className="beadring__cord" cx={120} cy={120} r={84} />
                <path className="beadring__top" d="M120 4L114 14L126 14Z" />
                {bad.map((i) => {
                  const [x, y] = at(i + 0.5);
                  return (
                    <circle key={`c${i}`} className="beadring__clash" cx={x} cy={y} r={w.length > 2 ? 34 : 60} role="button" tabIndex={0} aria-label="Strike out this pair" onClick={() => put(k, take(w, i))} onKeyDown={(e) => {
                      if (e.key !== "Enter" && e.key !== " ") return;
                      e.preventDefault();
                      put(k, take(w, i));
                    }} />
                  );
                })}
                {[...w].map((c, i) => {
                  const [x, y] = at(i);
                  const low = c.toLowerCase();
                  return (
                    <g key={i} className={`beadring__bead beadring__bead--${low}`}>
                      <circle cx={x} cy={y} r={19} />
                      <text x={x} y={y + 6}>
                        {low}
                        {c !== low && <tspan dy={-6} fontSize={12}>−1</tspan>}
                      </text>
                    </g>
                  );
                })}
              </svg>
              <figcaption>
                <i>{k ? "v" : "u"}</i> = <Word w={own[k]} powers />
                <br />
                From the top: <Word w={w} powers />
              </figcaption>
            </figure>
          );
        })}
      </div>
      <div className="choose">
        <button type="button" disabled={rings[1].length < 2} onClick={() => (set([rings[0], turned(rings[1], 1)]), count(turns + 1))}>
          Turn the second ring
        </button>
        <button type="button" onClick={() => start(own)}>
          Begin again
        </button>
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "4em" } as React.CSSProperties}>
        {open ? (
          <p>Some neighbours are inverse to each other. Press the marked pairs to strike them out.</p>
        ) : equal ? (
          <p>
            The rings agree, so the words are conjugate. {g !== null && <>One has <i>u</i> = <i>g v g</i><sup>−1</sup> with <i>g</i> = <Word w={g} powers />.</>}
          </p>
        ) : rings[0].length !== rings[1].length ? (
          <p>Nothing more can be struck out, and the rings have different numbers of beads. So the words are not conjugate.</p>
        ) : turns >= rings[1].length - 1 && g === null ? (
          <p>You have seen the second ring from every beginning, and it never agrees with the first one. So the words are not conjugate.</p>
        ) : (
          <p>Nothing more can be struck out. Turn the second ring. Can it look like the first one?</p>
        )}
      </div>
    </>
  );
}
