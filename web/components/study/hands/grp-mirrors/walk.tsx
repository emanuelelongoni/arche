"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { CUBE, TETRA, UPRIGHT, act, between, crossed, cross, fold, length, twice, unit, way, type Group, type V } from "./mirrors.ts";
import { Sphere, Mark, beside, outline, path, space } from "./sphere";

const WORLDS: { name: string; g: Group; letters: string; goals: string[]; first: string }[] = [
  { name: "Six rooms", g: UPRIGHT, letters: "12", goals: ["121", "21", ""], first: "1212" },
  { name: "The 24 rooms of the tetrahedron", g: TETRA, letters: "123", goals: ["213", "12132", "231", "1213", "121321"], first: "1232132" },
  { name: "The 48 rooms of the cube", g: CUBE, letters: "123", goals: ["2321", "32132", "123121", "232123", "121321323"], first: "3231321" },
];
const MOST = 24;
/** The great circle of a mirror. */
const circle = (n: V): V[] => {
  const e = unit(cross(n, Math.abs(n[0]) < 0.8 ? [1, 0, 0] : [0, 1, 0]));
  const f = cross(n, e);
  return Array.from({ length: 121 }, (_, k) => {
    const [c, s] = [Math.cos((k * Math.PI) / 60), Math.sin((k * Math.PI) / 60)];
    return [0, 1, 2].map((i) => c * e[i] + s * f[i]) as V;
  });
};

/** A walk from room to room. If it crosses a mirror twice, the part between can be folded over. */
export default function Walk() {
  const [n, go] = useState(1);
  const [word, write] = useState(WORLDS[1].first);
  const [goal, aim] = useState(0);
  const [last, tell] = useState("");
  const w = WORLDS[n];
  const g = w.g;
  const flag = w.goals[goal % w.goals.length];
  const here = act(g, word, g.middle);
  const there = act(g, flag, g.middle);
  const pair = twice(g, word);
  const least = length(g, word);
  const left = between(g, here, there);
  const step = (c: string) => (write(word + c), tell(""));
  const start = (i: number) => (go(i), write(WORLDS[i].first), aim(0), tell(""));
  const middles = Array.from({ length: word.length + 1 }, (_, i) => act(g, word.slice(0, i), g.middle));
  const line = pair && crossed(g, word)[pair[0]];
  return (
    <>
      <Choose names={WORLDS.map((x) => x.name)} at={n} on={start} label="Which rooms" />
      <div className="duo">
        <Sphere g={g} radius={[1.05, 4, 4.7][n]} half={!n} label={`Rooms between mirrors. The walk ${word || "without letters"} begins in the shaded room`}>
          {(at, size) => (
            <>
              <path className="globe__home" d={outline(g, "", at)} />
              {line && <path className="globe__twice" d={path(at, circle(line).filter((q) => Math.hypot(...at(q)) < (n ? 12 * size : size / 1.049)))} />}
              {middles.slice(1).map((m, i) => (
                <path key={i} className={`globe__walk ${pair && i > pair[0] && i < pair[1] ? "globe__walk--between" : ""}`} d={path(at, way(middles[i], m, 12))} />
              ))}
              <circle className="globe__flag" cx={at(there)[0]} cy={at(there)[1]} r={Math.min(size / 32, 0.75 * space(g, flag, at))} />
              <circle className="globe__here" cx={at(here)[0]} cy={at(here)[1]} r={Math.min(size / 50, 0.15 * space(g, word, at))} />
              {[...w.letters].map((c, i) => <Mark key={c} at={at} x={beside(g, word, i)} size={n ? 0.13 : 0.075} most={n ? 0.42 : 0.12}>{c}</Mark>)}
            </>
          )}
        </Sphere>
        <div>
          <p className="wordline" aria-live="polite">
            {word ? [...word].map((c, i) => <span key={i} className={pair?.includes(i) ? "letter letter--twice" : "letter"}>{c}</span>) : <i>no letter</i>}
          </p>
          <div className="choose" role="group" aria-label="Go through a wall">
            {[...w.letters].map((c) => <button key={c} type="button" disabled={word.length >= MOST} onClick={() => step(c)}>Wall {c}</button>)}
          </div>
          <div className="choose">
            <button type="button" disabled={!pair} onClick={() => pair && (tell(`The letters ${word[pair[0]]} and ${word[pair[1]]} are gone, and the walk ends in the same room.`), write(fold(word, pair)))}>Fold</button>
            <button type="button" disabled={!word} onClick={() => (write(word.slice(0, -1)), tell(""))}>One step back</button>
            <button type="button" onClick={() => (write(""), tell(""))}>Go home</button>
            <button type="button" onClick={() => (aim(goal + 1), tell(""))}>Another goal</button>
          </div>
          <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
            <p>{word.length} {word.length === 1 ? "letter" : "letters"}. {least} {least === 1 ? "mirror separates" : "mirrors separate"} you from the shaded room.</p>
            {pair ? <p>The marked mirror is crossed more than once. Two of the letters that cross it are marked. Fold the part between over it.</p> : <p>No mirror is crossed more than once. No shorter walk ends here.</p>}
            {last && <p>{last}</p>}
            <p>{left ? `${left} ${left === 1 ? "mirror separates" : "mirrors separate"} your room from the room with the ring.` : "You are in the room with the ring."}</p>
          </div>
        </div>
      </div>
    </>
  );
}
