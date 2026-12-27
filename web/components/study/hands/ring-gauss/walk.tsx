"use client";

import { useMemo, useState } from "react";
import { Choose } from "../kit";
import { GAUSS, say, type Num } from "../ring-quadratic/ring";
import { island, isStone, steps } from "./stones";
import "../ring-quadratic/grid.css";

const LENGTHS = [
  { s2: 2, name: "√2" },
  { s2: 4, name: "2" },
  { s2: 8, name: "√8" },
];
const [W, H, D] = [560, 440, 40];
const small = (z: Num[], s: number, at: (z: Num) => readonly [number, number]) => z.map((w) => `M${(at(w)[0] - s).toFixed(1)} ${at(w)[1].toFixed(1)}a${s} ${s} 0 1 0 ${2 * s} 0a${s} ${s} 0 1 0 ${-2 * s} 0`).join("");

/** The reader walks from stone to stone. */
export default function Walk() {
  const [len, choose] = useState(0);
  const [way, go] = useState<Num[]>([[1, 1]]);
  const [map, open] = useState(false);
  const { s2, name } = LENGTHS[len];
  const here = way.at(-1)!;
  const all = useMemo(() => island([1, 1], s2), [s2]);
  const near = steps(s2).map(([x, y]): Num => [here[0] + x, here[1] + y]).filter((z) => isStone(...z));
  const been = new Set(way.map(String));
  const fresh = near.filter((z) => !been.has(z.join()));
  const far = Math.max(...all.map(([x, y]) => x * x + y * y));
  const step = (z: Num) => go([...way, z]);
  const begin = (i: number) => {
    choose(i);
    go([[1, 1]]);
  };
  // The window follows the walker. The map shows the whole island.
  const R = Math.sqrt(far) * 1.12;
  const scale = map ? H / 2 / R : D;
  const mid: Num = map ? [0, 0] : here;
  const at = ([x, y]: Num) => [W / 2 + (x - mid[0]) * scale, H / 2 - (y - mid[1]) * scale] as const;
  const seen: Num[] = [];
  if (!map) for (let y = here[1] - 5; y <= here[1] + 5; y++) for (let x = here[0] - 6; x <= here[0] + 6; x++) if (isStone(x, y)) seen.push([x, y]);
  const [ox, oy] = at([0, 0]);
  return (
    <>
      <p>You stand on a stone. Press one of the ringed stones to step on it.</p>
      <Choose names={LENGTHS.map((l) => `steps up to ${l.name}`)} at={len} on={begin} label="The longest step" />
      <div className="duo">
        <svg viewBox={`0 0 ${W} ${H}`} className="art art--square" role="group" aria-label={map ? `The island of 1 + i, with ${all.length} stones` : `You stand on ${say(GAUSS, here)}`}>
          <rect width={W} height={H} rx={14} className="rq-field" />
          {ox > 0 && ox < W && <path className="guide" d={`M${ox} 0V${H}`} />}
          {oy > 0 && oy < H && <path className="guide" d={`M0 ${oy}H${W}`} />}
          {map ? (
            <path className="rq-on" d={small(all, Math.max(1.1, +(scale * 0.36).toFixed(1)), at)} />
          ) : (
            <>
              <path className="rq-stone" d={small(seen, 6, at)} />
              <path className="rq-on" d={small(seen.filter((z) => been.has(z.join())), 7, at)} />
            </>
          )}
          <path className="rq-path" d={`M${way.slice(-60).filter((z) => map || (Math.abs(z[0] - here[0]) <= 6 && Math.abs(z[1] - here[1]) <= 5)).map((z) => at(z).map((v) => v.toFixed(1)).join(" ")).join("L")}`} opacity={0.5} />
          {!map &&
            near.map((z) => (
              <circle
                key={z.join()}
                cx={at(z)[0]}
                cy={at(z)[1]}
                r={15}
                className="rq-step"
                data-new={fresh.includes(z) || undefined}
                role="button"
                tabIndex={0}
                aria-label={`Step to ${say(GAUSS, z)}`}
                onClick={() => step(z)}
                onKeyDown={(e) => {
                  if (e.key !== "Enter" && e.key !== " ") return;
                  e.preventDefault();
                  step(z);
                }}
              />
            ))}
          <circle cx={at(here)[0]} cy={at(here)[1]} r={map ? 6 : 10} className="found" />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "12em" } as React.CSSProperties}>
          <p className="big">
            {map ? `The island has ${all.length} stones.` : way.length === 1 ? "You begin on 1 + i." : fresh.length ? `You are on ${say(GAUSS, here)}.` : `${say(GAUSS, here)}: from here there is no new stone.`}
          </p>
          <p>
            {map
              ? `No step of length at most ${name} leads away from it. The farthest stones have the distance √${far}, about ${Math.sqrt(far).toFixed(1)}, from 0.`
              : `${been.size} ${been.size === 1 ? "stone" : "stones"} of the ${all.length} on this island you have seen, and you are √${here[0] ** 2 + here[1] ** 2} away from 0. ${fresh.length ? `${fresh.length} ${fresh.length === 1 ? "stone" : "stones"} within reach ${fresh.length === 1 ? "is" : "are"} new.` : "Go back and try another way, or look at the whole island."}`}
          </p>
        </div>
      </div>
      <p className="hands__acts">
        <button type="button" className="drill__link" onClick={() => open(!map)}>
          {map ? "Go on walking" : "Show the whole island"}
        </button>
        <button type="button" className="drill__link" disabled={way.length < 2} onClick={() => go(way.slice(0, -1))}>
          One step back
        </button>
        <button type="button" className="drill__link" onClick={() => { go([[1, 1]]); open(false); }}>
          Begin again
        </button>
      </p>
    </>
  );
}
