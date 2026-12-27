"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { clamp } from "../numbers";
import { ringWay } from "./draw";
import { cycles, laid, mixed, on, upTo, type Perm } from "./perm";
import "./rings.css";
import "./boxes.css";

const FEW: Perm = [3, 0, 7, 5, 4, 1, 2, 6];
/** A first arrangement for a hundred people, always the same, so that server and browser draw one picture. */
const HUNDRED = (() => {
  let x = 20;
  return mixed(100, () => (x = (x * 16807) % 2147483647) / 2147483647);
})();
const longest = (p: Perm) => Math.max(...cycles(p).map((c) => c.length));
/** The chance that no cycle is longer than k, for n / 2 ≤ k ≤ n. */
const chance = (n: number, k: number) => upTo(n - k).reduce((t, i) => t - 1 / (k + 1 + i), 1);

/** The game with the boxes, played by the plan. The reader asks for new arrangements, and follows one person. */
export default function Boxes() {
  const [{ p, who, may, won, games }, set] = useState({ p: HUNDRED, who: 0, may: 50, won: 0, games: 0 });
  const n = p.length;
  const all = cycles(p);
  const { rings, k } = laid(all, 900, 470, n > 8 ? 40 : 90, n > 8 ? 14 : 34);
  const mine = all.find((c) => c.includes(who))!;
  const need = mine.length;
  const long = longest(p);
  const lost = all.filter((c) => c.length > may).reduce((t, c) => t + c.length, 0);
  const play = (times: number) => {
    let [q, w] = [p, won];
    for (let i = 0; i < times; i++) if (longest((q = mixed(n, Math.random))) <= may) w++;
    set({ p: q, who, may, won: w, games: games + times });
  };
  const from = mine.indexOf(who);
  const path = [...mine.slice(from), ...mine.slice(0, from)];
  return (
    <>
      <Choose
        names={["8 people", "100 people"]}
        at={n === 8 ? 0 : 1}
        on={(i) => set(i ? { p: HUNDRED, who: 0, may: 50, won: 0, games: 0 } : { p: FEW, who: 0, may: 4, won: 0, games: 0 })}
        label="How many people"
      />
      <p>
        Each may open <Scrub value={may} min={n / 2} max={n} px={n > 8 ? 8 : 26} label="How many boxes each may open" on={(v) => set({ p, who, may: v, won: 0, games: 0 })} /> boxes. The dark way is that of person{" "}
        <Scrub value={who + 1} min={1} max={n} px={n > 8 ? 8 : 26} label="Whose way" on={(v) => set({ p, who: clamp(v - 1, 0, n - 1), may, won, games })} />, and red circles are too long.
      </p>
      <svg viewBox="0 0 900 470" className="art art--square rings boxes" role="img" aria-label={`Circles of ${all.map((c) => c.length).sort((a, b) => b - a).join(", ")} boxes`}>
        {rings.map((g) => {
          const [its, bad] = [g.points.includes(who), g.points.length > may];
          const spot = n > 8 ? 9 * k : 24 * k;
          return (
            <g key={g.points[0]} data-mine={its || undefined} data-bad={bad || undefined}>
              <path className="pway" d={ringWay(g, spot * 1.2, n > 8 ? 0 : 11)} />
              {g.points.map((x, i) => {
                const [cx, cy] = on(g, i);
                return n > 8 ? (
                  <circle key={x} cx={cx} cy={cy} r={(x === who ? 1.7 : 1) * spot} className={x === who ? "box box--who" : "box"} />
                ) : (
                  <g key={x} transform={`translate(${cx} ${cy})`}>
                    <circle r={spot} className={x === who ? "box box--who" : "box"} />
                    <text y={8}>{x + 1}</text>
                  </g>
                );
              })}
            </g>
          );
        })}
      </svg>
      <p className="hands__acts">
        <button type="button" className="btn btn--primary" onClick={() => play(1)}>
          Fill the boxes anew
        </button>
        <button type="button" className="btn" onClick={() => play(100)}>
          Play a hundred games
        </button>
      </p>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9.5em" } as React.CSSProperties}>
        <p className="big">{long <= may ? `The longest circle has ${long} boxes. All find their names.` : `One circle has ${long} boxes. ${lost === n ? "Nobody finds" : `${lost} people do not find`} their name${lost === n ? "" : "s"}.`}</p>
        <p>
          Person {who + 1} opens the boxes {path.slice(0, 5).map((x) => x + 1).join(", ")}
          {need > 5 ? ", …" : ""} and would find their own number in box number {need} of the way: {need <= may ? "in time" : "too late"}.
        </p>
        <p>
          {games ? `Won ${won} of ${games} ${games === 1 ? "game" : "games"}. ` : "Fill the boxes anew, and keep count. "}
          The chance to win is {chance(n, may).toFixed(4)}, and a single person has the chance {may}/{n}.
        </p>
      </div>
    </>
  );
}
