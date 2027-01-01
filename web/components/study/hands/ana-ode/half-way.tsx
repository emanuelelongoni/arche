"use client";

import { useRef, useState } from "react";
import { Choose, Scrub } from "../kit";
import { dec } from "../numbers";
import { Axes, Board, OwnSquare, Square, plane } from "../ana-plane/parts";
import { apply, exp, num, same, times, type Four, type Pair } from "../ana-plane/two";
import { law } from "./logs";

const GIVEN: { name: string; M: Four }[] = [
  { name: "a turn that grows", M: [1, -1.5, 1.5, 1] },
  { name: "a push to the side", M: [1, 1.5, 0, 1] },
  { name: "half a turn", M: [-1, 0, 0, -1] },
  { name: "a reflection", M: [-1, 0, 0, 1] },
  { name: "two turned round", M: [-1.5, 0, 0, -1] },
];
/** The letter F: it shows where it is turned over. */
const F: Pair[] = [[0, 0], [0.2, 0], [0.2, 0.4], [0.5, 0.4], [0.5, 0.6], [0.2, 0.6], [0.2, 0.8], [0.7, 0.8], [0.7, 1], [0, 1]];
const WHY = {
  flat: ["No law leads there.", "Your map presses the plane flat: its determinant is 0. But whatever e to the power of B does, e to the power of −B can undo."],
  over: ["No law leads there.", "The determinant is negative: the letter has been turned over. On the way there its area would have to be 0 at some moment."],
  factors: ["No real law leads there.", "The determinant is positive, but there are two different negative eigenvalues. Two directions are turned round, each with a factor of its own, and so they cannot turn together in their plane."],
  line: ["No real law leads there.", "The determinant is positive, but the only eigenvalue is negative, and only one line is turned round into itself. It could not turn alone."],
};

/** A real map of the plane as the end of a motion with a law that never changes, and the state at any moment of it. */
export default function HalfWay() {
  const [{ M, t, k }, set] = useState({ M: GIVEN[0].M, t: 0.5, k: 0 });
  const box = useRef<SVGSVGElement>(null);
  const l = law(M, k);
  const at = (s: number) => ("B" in l ? exp(times(s, l.B)) : M);
  const R = at(t);
  const p = plane(230, 200, 82);
  const letter = (A: Four) => `${p.path(F.map((v) => apply(A, v)))}Z`;
  const way = (v: Pair) => p.path(Array.from({ length: 201 }, (_, i) => apply(at(i / 200), v)));
  return (
    <>
      <p>Your own map M. The broken letter is the first picture, the brown one the second. What happened between them?</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => same(g.M, M))} on={(i) => set((s) => ({ ...s, M: GIVEN[i].M, k: 0 }))} label="A map to begin with" />
      <div className="duo">
        <Board box={box} label="The letter F, its image under M, and a state between them">
          <Axes p={p} />
          {"B" in l && [[0, 1], [0.7, 1]].map((v) => <path key={v[0]} className="pl-line" d={way(v as Pair)} />)}
          <path className="pl-fill pl-fill--none" d={letter([1, 0, 0, 1])} />
          <path className="pl-fill pl-fill--b" d={letter(M)} />
          {"B" in l && <path className="pl-fill" d={letter(R)} />}
        </Board>
        <div className="duo__say" aria-live="polite" style={{ "--say": "21em" } as React.CSSProperties}>
          <p>
            <i>M</i> = <OwnSquare of={M} on={(A) => set((s) => ({ ...s, M: A }))} min={-3} max={3} step={0.5} show={(v) => num(v, 1)} name="M" />
          </p>
          {"B" in l ? (
            <>
              <p>
                Stop the film at <Scrub value={t} min={0} max={1} step={0.05} label="The moment between the two pictures" show={(v) => dec(v)} on={(v) => set((s) => ({ ...s, t: Math.round(v * 20) / 20 }))} />
                {l.many && (
                  <>
                    , and let the full turns more be <Scrub value={k} min={-1} max={1} px={30} label="Full turns more" on={(v) => set((s) => ({ ...s, k: v }))} />
                  </>
                )}
                .
              </p>
              <p className="big">{t === 0.5 ? "Half way the map is" : t === 0 ? "At the beginning it is" : t === 1 ? "At the end it is" : "At this moment it is"}</p>
              <p>
                <Square of={R} show={(v) => num(v)} />
              </p>
              <p>
                {t === 0.5 && "Do this twice, and you have M. "}
                {l.many ? "There are infinitely many laws for the same two pictures. Change the number of full turns, and only the end stays." : "This is the only real law that leads to M. No turn can be hidden in it."}
              </p>
            </>
          ) : (
            <>
              <p className="big">{WHY[l.why][0]}</p>
              <p>{WHY[l.why][1]}</p>
              {l.why === "factors" || l.why === "line" ? <p>With complex numbers there is one.</p> : null}
            </>
          )}
        </div>
      </div>
    </>
  );
}
