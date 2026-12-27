"use client";

import { Scrub, kept } from "../kit";
import { Count, count } from "../grp-shared/board";
import { bracelets, mirrored, necklaces, turned } from "./numbers";
import "./necklace.css";

const own = kept({ n: 6, k: 2, j: 2, a: 0 });
const place = (i: number, n: number, r: number) => {
  const t = (2 * Math.PI * i) / n;
  return [Math.round(200 + r * Math.sin(t)), Math.round(190 - r * Math.cos(t))];
};

/** The reader's own ring of beads. `turn` shows the cycles of a turn, `mirror` those of a reflection. */
export default function Necklace({ show = "turn" }: { show?: "turn" | "mirror" }) {
  const { n, k, j, a } = own.use();
  const turn = show === "turn";
  const cycles = turn ? turned(n, j % n) : Array.from({ length: n }, (_, i) => [i, (a - i + n) % n]).filter(([x, y]) => x <= y).map(([x, y]) => (x === y ? [x] : [x, y]));
  const c = cycles.length;
  const [N, B] = [necklaces(n, k), bracelets(n, k)];
  const stay = cycles.filter((x) => x.length === 1).length;
  const [ax, ay] = place(a / 2, n, 178);
  const [bx, by] = place(a / 2 + n / 2, n, 178);
  const each = Array.from({ length: n }, (_, i) => turned(n, i).length);
  return (
    <>
      <p>
        {turn ? "A ring with" : "Your ring with"} <Scrub value={n} min={3} max={12} px={20} label="How many beads" on={(v) => own.set({ n: v, j: Math.min(j, v - 1), a: Math.min(a, v - 1) })} /> beads in <Scrub value={k} min={1} max={5} px={26} label="How many colours" on={(v) => own.set({ k: v })} /> {k === 1 ? "colour" : "colours"},{" "}
        {turn ? (
          <>
            turned by <Scrub value={j} min={0} max={n - 1} px={20} label="By how many places" on={(v) => own.set({ j: v })} /> {j === 1 ? "place" : "places"}.
          </>
        ) : (
          <>
            turned over about axis number <Scrub value={a + 1} min={1} max={n} px={20} label="Which axis" on={(v) => own.set({ a: v - 1 })} />.
          </>
        )}
      </p>
      <div className="duo">
        <svg viewBox="0 0 400 380" className="art art--square ring" role="img" aria-label={cycles.map((x) => x.join(" ")).join("; ")}>
          {!turn && <path d={`M${ax} ${ay}L${bx} ${by}`} strokeDasharray="6 6" />}
          {cycles.map((x, i) => (
            <g key={i} className={turn ? (i ? undefined : "first") : x.length === 1 ? "stay" : undefined}>
              {x.length > 1 && <path d={"M" + x.map((y) => place(y, n, 138).join(" ")).join("L") + "Z"} />}
              {x.map((y) => {
                const [px, py] = place(y, n, 138);
                return (
                  <g key={y}>
                    <circle cx={px} cy={py} r={20} />
                    <text x={px} y={py + 6}>
                      {y}
                    </text>
                  </g>
                );
              })}
            </g>
          ))}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">
            {turn ? `${Count(c, "cycle")} of ${count(n / c, "bead")}.` : `${stay ? count(stay, "bead") : "No bead"} ${stay < 2 ? "stays" : "stay"}, and ${(n - stay) / 2} ${(n - stay) / 2 === 1 ? "pair changes" : "pairs change"} places.`}
          </p>
          <p>
            One colour for each cycle: {k}
            <sup>{c}</sup> = {k ** c} of the {k ** n} colourings look the same afterwards.
          </p>
          {turn ? (
            <p>
              All {n} turns together leave {each.map((x) => k ** x).join(" + ")} = {N * n} unchanged. So there are {N * n}/{n} = {N} {N === 1 ? "necklace" : "necklaces"}.
            </p>
          ) : (
            <p>
              {N} {N === 1 ? "necklace" : "necklaces"} and {B} {B === 1 ? "bracelet" : "bracelets"}. {N === B ? "So a turn carries each of your necklaces to its mirror image." : `So ${N - B === 1 ? "one pair" : `${N - B} pairs`} of necklaces ${N - B === 1 ? "consists" : "consist"} of two mirror images, and no turn carries the one to the other.`}
            </p>
          )}
          {!turn && mirrored(n, a) !== mirrored(n, (a + 1) % n) && <p>Take the next axis, and the number of cycles changes: {n} is even.</p>}
        </div>
      </div>
    </>
  );
}
