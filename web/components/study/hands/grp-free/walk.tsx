"use client";

import { useState } from "react";
import { ball, pairs, partner, reduce, spot, strike } from "./words";
import { Word } from "./word";
import "./free.css";

const FAR = 4;
const LONG = 12;
const xy = (r: string) => {
  const [x, y] = spot(r);
  return [150 + x, 150 - y].map((v) => v.toFixed(1)).join(" ");
};
const ROADS = ball(FAR).filter(Boolean);

/** The reader writes a word and strikes out pairs. In the tree of reduced words the end of the walk stays. */
export default function Walk() {
  const [w, put] = useState("abBbAa");
  const [struck, count] = useState(0);
  const here = reduce(w);
  const stops = Array.from({ length: w.length + 1 }, (_, i) => reduce(w.slice(0, i)));
  const free = pairs(w);
  const write = (c: string) => (put(w + c), count(0));
  return (
    <div className="duo">
      <svg viewBox="0 0 300 300" className="art art--square town" role="img" aria-label="The tree of reduced words, and the walk of the word in it">
        {ROADS.map((r) => (
          <path key={r} className={`town__road town__road--${r.at(-1)!.toLowerCase()}`} d={`M${xy(r.slice(0, -1))}L${xy(r)}`} />
        ))}
        <path className="town__walk" d={`M${stops.map(xy).join("L")}`} />
        <path className="town__way" d={`M${Array.from({ length: here.length + 1 }, (_, i) => xy(here.slice(0, i))).join("L")}`} />
        <circle className="town__start" cx={150} cy={150} r={5} />
        <circle className="town__end" cx={xy(here).split(" ")[0]} cy={xy(here).split(" ")[1]} r={8} />
      </svg>
      <div>
        <p className="wordline" aria-label="The word">
          {w ? (
            [...w].map((c, i) =>
              free.includes(i) || free.includes(i - 1) ? (
                <button key={i} type="button" className="word__pair" aria-label={`Strike out the pair at place ${free.includes(i) ? i + 1 : i}`} onClick={() => (put(strike(w, free.includes(i) ? i : i - 1)), count(struck + 1))}>
                  <Word w={c} />
                </button>
              ) : (
                <Word key={i} w={c} />
              ),
            )
          ) : (
            <Word w="" />
          )}
        </p>
        <div className="choose" role="group" aria-label="Write a letter at the end">
          {[..."aAbB"].map((c) => (
            <button key={c} type="button" disabled={w.length >= LONG || reduce(w + c).length > FAR} onClick={() => write(c)}>
              <Word w={c} />
            </button>
          ))}
          <button type="button" onClick={() => (put(""), count(0))}>
            Empty
          </button>
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
          {free.length > 0 ? (
            <p>
              The underlined letters stand beside their partners. Press one to strike out the pair.{" "}
              {struck > 0 ? "The walk has lost a dead end, and its end has not moved." : "The walk has dead ends, and it stops at the large point."}
            </p>
          ) : (
            <p>{w ? `Nothing can be struck out. The walk goes straight to its end, ${w.length} ${w.length === 1 ? "step" : "steps"} away.` : "The empty word. The walk stays at the beginning."}</p>
          )}
          {w.length >= LONG ? <p>The word is long enough now.</p> : here.length === FAR && [..."aAbB"].some((c) => partner(c) !== here.at(-1)) ? <p>The drawing ends here. Only the road back is left.</p> : null}
        </div>
      </div>
    </div>
  );
}
