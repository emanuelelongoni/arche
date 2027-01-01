"use client";

import { useRef, useState } from "react";
import { Choose, Grip, Scrub } from "../kit";
import { dec } from "../numbers";
import { Axes, Board, OwnSquare, plane } from "../ana-plane/parts";
import { apply, exp, mul, num, same, size, times, type Four, type Pair } from "../ana-plane/two";
import { pieces } from "./lengths";

const TURN: Four = [0, -1, 1, 0];
const GIVEN: { name: string; A: Four }[] = [
  { name: "a turn that grows", A: [0.5, -1, 1, 0.5] },
  { name: "a saddle", A: [1, 0, 0, -1] },
  { name: "a push to the side", A: [0, 1.5, 0, 0] },
  { name: "nothing", A: [0, 0, 0, 0] },
];
const nice = (v: number) => (v >= 100 ? Math.round(v) : dec(v, v < 0.01 ? 4 : 2));

/** The series of e to the power of tA as a way of straight pieces: for the quarter turn (`turn`), and for a map of the reader's own (`own`). */
export default function Pieces({ show = "turn" }: { show?: "turn" | "own" }) {
  const mine = show === "own";
  const [{ A, t, from }, set] = useState({ A: mine ? GIVEN[0].A : TURN, t: mine ? 1.5 : 1.2, from: (mine ? [1, 1] : [1, 0]) as Pair });
  const box = useRef<SVGSVGElement>(null);
  const way = pieces(A, t, from);
  const end = apply(exp(times(t, A)), from);
  const road = Array.from({ length: 61 }, (_, i) => apply(exp(times((t * i) / 60, A)), from));
  const far = Math.max(1.35, ...[...way, ...road].map((q) => size(q)));
  const p = plane(230, 200, 180 / far);
  const longs = way.slice(1).map((q, i) => Math.hypot(q[0] - way[i][0], q[1] - way[i][1]));
  const longest = Math.max(0, ...longs);
  const which = longs.indexOf(longest) + 1;
  const still = size(A) === 0;
  const stops = !still && size(mul(A, A)) === 0;
  const [gx, gy] = p.at(from);
  const angle = Math.round((t * 180) / Math.PI);
  const rounds = (n: number, text: string) => (
    <button type="button" className="drill__link" onClick={() => set((s) => ({ ...s, t: n }))}>
      {text}
    </button>
  );
  return (
    <>
      {mine && (
        <>
          <p>A map of your own, and a place p to begin at. The brown way is made of the pieces p, tAp, t²A²p/2 and so on. The green curve is the ride with the law x′ = Ax.</p>
          <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => same(g.A, A))} on={(i) => set((s) => ({ ...s, A: GIVEN[i].A }))} label="A map to begin with" />
        </>
      )}
      <div className="duo">
        <Board box={box} label={`The way of the pieces ends at (${dec(end[0])}, ${dec(end[1])})`} over={mine && <Grip svg={box} x={gx} y={gy} now={from[0]} min={-1.5} max={1.5} says={`(${dec(from[0], 1)}, ${dec(from[1], 1)})`} kind="a" label="The place p" move={(x, y) => { const q = p.back(x, y); set((s) => ({ ...s, from: q.map((v) => Math.max(-1.5, Math.min(1.5, Math.round(v * 2) / 2))) as Pair })); }} nudge={(d, up) => set((s) => ({ ...s, from: s.from.map((v, i) => (i === (up ? 1 : 0) ? Math.max(-1.5, Math.min(1.5, v + d / 2)) : v)) as Pair }))} />}>
          <Axes p={p} />
          {!mine && <circle cx={230} cy={200} r={180 / far} className="pl-line" />}
          <path className="pl-line pl-line--b" d={p.path([[0, 0], ...way])} />
          <path className="pl-line pl-line--a" d={p.path(road)} />
          <circle cx={p.at(end)[0]} cy={p.at(end)[1]} r={7} className="found" />
        </Board>
        <div className="duo__say" aria-live="polite" style={{ "--say": mine ? "17em" : "13em" } as React.CSSProperties}>
          {mine && (
            <p>
              <i>A</i> = <OwnSquare of={A} on={(M) => set((s) => ({ ...s, A: M }))} min={-2} max={2} step={0.5} show={(v) => dec(v, 1)} name="A" />
            </p>
          )}
          <p>
            <i>t</i> = <Scrub value={t} min={0} max={mine ? 2 : 6.3} step={0.1} label="The time t" show={(v) => dec(v, Math.abs(v * 10 - Math.round(v * 10)) < 1e-9 ? 1 : 3)} on={(v) => set((s) => ({ ...s, t: Math.round(v * 10) / 10 }))} />
          </p>
          {mine ? (
            <>
              <p className="big">
                The ride ends at ({num(end[0])},&nbsp;{num(end[1])}).
              </p>
              <p>
                {size(from) === 0
                  ? "You begin at 0, and there the velocity is 0. You stay."
                  : still
                    ? "Every velocity is 0, and nobody moves. All pieces but the first are 0."
                    : t === 0
                      ? "No time has passed."
                      : stops
                        ? "A² = 0, so the series stops: after p and tAp there is nothing more to add. The ride is straight and steady."
                        : longs.length === 0
                          ? "At this place the velocity is 0. You stay."
                          : "The pieces are not the ride. But they arrive at the same place."}
              </p>
            </>
          ) : (
            <>
              <p className="big">{t === 0 ? "No time has passed, and you have not moved." : `The way ends on the circle, turned by ${angle}°.`}</p>
              <p>{t > 1 ? `The longest piece after the first is number ${which + 1}, with the length ${nice(longest)}. ${far > 5 ? "The circle has the radius 1, and the way goes far beyond it and comes back." : ""}` : t === 0 ? "" : t === 1 ? "The first two pieces are equally long. After that each is shorter than the one before." : "Every piece is shorter than the one before."}</p>
              <p className="hands__acts">
                {rounds(Math.PI / 2, "A quarter of a round")}
                {rounds(Math.PI, "Half a round")}
                {rounds(2 * Math.PI, "A full round")}
              </p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
