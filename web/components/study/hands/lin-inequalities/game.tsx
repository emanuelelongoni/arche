"use client";

import { useRef, type ReactNode } from "react";
import { Choose, Frac, Grip, Scrub, kept } from "../kit";
import { against, least, most, num, pays, quo, solve, type Game, type Q } from "./strategies";
import "./inequalities.css";

const GIVEN: { name: string; g: Game }[] = [
  { name: "the coin", g: [[2, 0], [0, 1]] },
  { name: "nine on the left", g: [[9, 0], [0, 1]] },
  { name: "win or lose one", g: [[1, -1], [-1, 1]] },
  { name: "one guess is always better", g: [[3, 1], [2, 0]] },
];
const own = kept<{ g: Game; p: Q; q: Q }>({ g: GIVEN[0].g, p: quo(1, 2), q: quo(1, 2) });
const n1 = (x: number) => +x.toFixed(1);
const X = (s: number) => n1(40 + 260 * s);

/** The shares that can be chosen: all twelfths and the best one. */
const shares = (best: Q) => [...Array.from({ length: 13 }, (_, k) => quo(k, 12)), best].sort((s, t) => num(s) - num(t)).filter((s, i, all) => !i || num(s) !== num(all[i - 1]));

/** The two averages over all shares of one side, and what this side is sure of. */
function Side({ ends, share, best, sure, on, kind, label, axis, Y }: { ends: [[number, number], [number, number]]; share: Q; best: Q; sure: Q; on: (s: Q) => void; kind: "a" | "b"; label: string; axis: string; Y: (v: number) => number }) {
  const svg = useRef<SVGSVGElement>(null);
  const all = shares(best);
  const at = all.findIndex((s) => num(s) === num(share));
  const pick = kind === "a" ? Math.min : Math.max;
  const [[l0, r0], [l1, r1]] = ends;
  const turn = r0 - l0 - r1 + l1 ? (l1 - l0) / (r0 - l0 - r1 + l1) : -1;
  const stops = [0, ...(turn > 0 && turn < 1 ? [turn] : []), 1];
  const edge = stops.map((s) => `${X(s)} ${Y(pick(l0 + s * (r0 - l0), l1 + s * (r1 - l1)))}`).join("L");
  return (
    <svg ref={svg} viewBox="0 0 340 320" className="art art--square halves" role="group" aria-label={label}>
      <path className="axis" d={`M40 20V290M300 20V290M40 ${Y(0)}H300`} />
      <path className="halves__edge" d={`M40 ${Y(l0)}L300 ${Y(r0)}M40 ${Y(l1)}L300 ${Y(r1)}`} />
      <path className={kind === "a" ? "halves__low" : "halves__high"} d={`M${edge}`} />
      <path className="halves__level" d={`M40 ${Y(num(sure))}H300`} />
      <text x={170} y={314}>
        {axis}
      </text>
      <text x={28} y={Y(0) + 5}>
        0
      </text>
      <Grip
        svg={svg}
        x={X(num(share))}
        y={Y(num(sure))}
        now={+num(share).toFixed(3)}
        min={0}
        max={1}
        says={`${share.n} of ${share.d}`}
        kind={kind}
        label={label}
        move={(x) => on(all.reduce((s, t) => (Math.abs(X(num(t)) - x) < Math.abs(X(num(s)) - x) ? t : s)))}
        nudge={(d) => on(all[Math.max(0, Math.min(all.length - 1, at + d))])}
      />
    </svg>
  );
}

/** A game of the reader's own with two choices on each side: what each side can be sure of. */
export default function Play() {
  const { g, p, q } = own.use();
  const best = solve(g);
  const [low, high] = [least(against(g, p)), most(pays(g, q))];
  const [bottom, top] = [Math.min(0, ...g.flat()), Math.max(1, ...g.flat())];
  const Y = (v: number) => n1(280 - ((v - bottom) / (top - bottom)) * 250);
  const near = (s: Q, now: Q) => (shares(now).some((t) => num(t) === num(s)) ? s : quo(Math.round(num(s) * 12), 12));
  const put = (n: Game) => {
    const b = solve(n);
    own.set({ g: n, p: near(p, b.p), q: near(q, b.q) });
  };
  const cell = (i: 0 | 1, j: 0 | 1, says: string) => <Scrub value={g[i][j]} min={-5} max={9} px={16} label={says} on={(v) => put(g.map((r, k) => r.map((x, l) => (k === i && l === j ? v : x))) as Game)} />;
  const f = (s: Q): ReactNode => (s.d === 1 ? <>{s.n < 0 ? "−" : ""}{Math.abs(s.n)}</> : <Frac {...s} />);
  const meet = num(low) === num(high);
  return (
    <>
      <p>
        What the guesser gets: {cell(0, 0, "Hidden left, guessed left")} if the coin is left and is guessed left, {cell(1, 1, "Hidden right, guessed right")} if it is right and is guessed right. If the guess is left but the coin is right {cell(0, 1, "Hidden right, guessed left")}, and the other way round {cell(1, 0, "Hidden left, guessed right")}. With a negative number the guesser pays. The thick line shows the worse one of the two averages.
      </p>
      <Choose names={GIVEN.map((x) => x.name)} at={GIVEN.findIndex((x) => x.g.flat().join() === g.flat().join())} on={(i) => own.set({ g: GIVEN[i].g, p: quo(1, 2), q: quo(1, 2) })} label="A game to begin with" />
      <div className="duo duo--even" style={{ alignItems: "start" }}>
        <div>
          <Side ends={[[g[1][0], g[0][0]], [g[1][1], g[0][1]]]} share={p} best={best.p} sure={low} on={(s) => own.set({ p: s })} kind="a" label="How often the guesser says left" axis="how often left is guessed" Y={Y} />
          <p>
            The guesser says left with the probability {f(p)} and gets at least <b>{f(low)}</b> on average.
          </p>
        </div>
        <div>
          <Side ends={[[g[0][1], g[0][0]], [g[1][1], g[1][0]]]} share={q} best={best.q} sure={high} on={(s) => own.set({ q: s })} kind="b" label="How often the coin is hidden left" axis="how often left is hidden" Y={Y} />
          <p>
            The hider takes the left hand with the probability {f(q)} and pays at most <b>{f(high)}</b> on average.
          </p>
        </div>
      </div>
      <div aria-live="polite" style={{ minHeight: "7em" }}>
        <p className="big">
          {meet ? (
            <>They meet: the game is worth {f(low)}.</>
          ) : (
            <>
              {f(low)} ≤ what the game is worth ≤ {f(high)}
            </>
          )}
        </p>
        <p>{meet ? (best.open ? "Here nobody needs chance. Both could say openly what they will do." : "Neither side can do better on its own, whatever the other one knows.") : best.open ? "In this game chance is not needed. Look at the two ends of the lines." : "Move the two points until the dashed lines are at the same height."}</p>
      </div>
    </>
  );
}
