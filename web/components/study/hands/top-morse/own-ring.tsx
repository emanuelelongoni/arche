"use client";

import { Choose, kept } from "../kit";
import { round } from "../contours";
import { kind, marks } from "./landscape";
import "./surface.css";

const L = (s: string) => [...s].map((c) => c === "L");
const GIVEN = [
  { name: "a pass", low: L("LHLLHH") },
  { name: "a slope", low: L("LLLHHH") },
  { name: "a monkey saddle", low: L("LHLHLH") },
  { name: "a peak", low: L("LLLLL") },
];
const own = kept({ low: GIVEN[0].low });
const words = (n: number, one: string, more = `${one}s`) => `${["no", "one", "two", "three", "four", "five", "six", "seven", "eight", "nine"][n]} ${n === 1 ? one : more}`;

/** One corner with its ring of neighbours, each lower or higher as the reader wants. With `show=change` also what comes in with it when the water arrives. */
export default function OwnRing({ show }: { show?: "change" }) {
  const { low } = own.use();
  const n = low.length;
  const { kind: k, passes } = kind(low);
  const { members, pairs, stretches } = marks(low);
  const at = (i: number) => [round(230 + 150 * Math.sin((2 * Math.PI * i) / n)), round(190 - 150 * Math.cos((2 * Math.PI * i) / n))];
  const flip = (i: number) => own.set({ low: low.map((l, j) => (j === i ? !l : l)) });
  const size = (to: number) => own.set({ low: to > n ? [...low, false] : low.slice(0, to) });
  const change = 1 - members + pairs;
  return (
    <>
      <p>{show ? "This is still your ring. When the water reaches the corner in the middle, the lower neighbours are already wet." : "Touch a neighbour to make it lower (L) or higher (H) than the corner in the middle. Or begin with"}</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.low.length === n && g.low.every((l, i) => l === low[i]))} on={(i) => own.set({ low: GIVEN[i].low })} label="A ring" />
      <div className="duo">
        <svg viewBox="0 0 460 380" className="art art--square" role="group" aria-label="A corner and its neighbours">
          {low.map((l, i) => {
            const [[x, y], [a, b]] = [at(i), at((i + 1) % n)];
            const two = !!show && l && low[(i + 1) % n];
            return (
              <g key={i}>
                <path className="tile" data-wet={two || undefined} d={`M230 190L${x} ${y}L${a} ${b}Z`} />
                <path className="net" d={`M${x} ${y}L${a} ${b}`} data-wet={two || undefined} />
                <path className="net" d={`M230 190L${x} ${y}`} data-wet={(!!show && l) || undefined} />
              </g>
            );
          })}
          {low.map((l, i) => {
            const [x, y] = at(i);
            const act = () => flip(i);
            return (
              <g
                key={i}
                className="corner"
                data-low={l || undefined}
                transform={`translate(${x} ${y})`}
                role="button"
                tabIndex={0}
                aria-pressed={l}
                aria-label={`Neighbour ${i + 1}, ${l ? "lower" : "higher"}`}
                onClick={act}
                onKeyDown={(e) => {
                  if (e.key !== "Enter" && e.key !== " ") return;
                  e.preventDefault();
                  act();
                }}
              >
                <circle r={23} />
                <text y={6}>{l ? "L" : "H"}</text>
              </g>
            );
          })}
          <g className="corner" transform="translate(230 190)">
            <circle r={26} />
            <text y={7} className="sym">
              v
            </text>
          </g>
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": show ? "15em" : "11em" } as React.CSSProperties}>
          <p className="big">
            {k === "pit" ? "A pit. All neighbours are higher." : k === "peak" ? "A peak. All neighbours are lower." : passes === 0 ? "An even slope. It counts as no pass." : `${stretches} separate stretches of L. It counts as ${words(passes, "pass", "passes")}.`}
          </p>
          {show ? (
            <>
              <p>
                {members === 0 ? "The corner comes in alone." : `In come the corner, ${words(members, "edge")} to lower neighbours, and ${pairs ? `${words(pairs, "triangle")}, since one belongs to each two of them that stand side by side` : "no triangle, for no two of them stand side by side"}.`}
              </p>
              <p>
                <i>N</i> changes by 1 − {members} + {pairs} = {change < 0 ? "−" : ""}
                {Math.abs(change)}
                {k === "pass" || k === "slope" ? `, and this is 1\u00a0−\u00a0${stretches}` : ""}.
              </p>
              {k === "peak" && <p>The stretch has closed to a ring, so there is one pair more than in an open stretch of {n}.</p>}
            </>
          ) : (
            k !== "pit" && k !== "peak" && <p>{stretches === 1 ? "The lower neighbours stand side by side, once around the ring." : "Between two stretches of lower neighbours there is always a higher one."}</p>
          )}
          <p className="hands__acts">
            {n < 9 && (
              <button type="button" className="drill__link" onClick={() => size(n + 1)}>
                One neighbour more
              </button>
            )}
            {n > 3 && (
              <button type="button" className="drill__link" onClick={() => size(n - 1)}>
                One less
              </button>
            )}
          </p>
        </div>
      </div>
    </>
  );
}
