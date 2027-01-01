"use client";

import { useMemo, useRef, useState } from "react";
import { Choose, Grip, Scrub } from "../kit";
import { clamp } from "../numbers";
import { along, at, roads, turns, walk } from "./climb";
import "./climb.css";

const GIVEN = [
  { name: "this mountain", inner: [2, 1, 1.5, 0.5] },
  { name: "no dip in the east", inner: [2, 1, 1, 2] },
  { name: "deep dips", inner: [2.75, 0.25, 2.5, 0.5] },
];
const [FOOT, UP] = [290, 84];
// The summit stands in the middle, the first way comes from the left and the second from the right.
const X = (who: 0 | 1, s: number) => (who ? 660 - s * 105 : 30 + s * 105);
const Y = (h: number) => FOOT - h * UP;
const Q = (v: number) => 20 + v * 100;
const TIMES = ["", "once", "twice", "three times", "four times", "five times", "six times", "seven times", "eight times"];
const turning = (n: number) => (n ? `turns round ${TIMES[n] ?? `${n} times`}` : "never turns round");

/** The reader's own mountain, with two inner heights on each way, and the one walk that both climbers can make together. */
export default function OwnClimb() {
  const svg = useRef<SVGSVGElement>(null);
  const [inner, shape] = useState(GIVEN[0].inner);
  const [part, go] = useState(30);
  const ways = useMemo(() => [[0, inner[0], inner[1], 3], [0, inner[2], inner[3], 3]], [inner]);
  const [all, way] = useMemo(() => [roads(ways[0], ways[1]), walk(ways[0], ways[1])], [ways]);
  const now = along(way, ways[0], part / 100);
  const used = way.slice(1).map((p, i) => [way[i], p].flat().map((v) => v.toFixed(4)));
  const island = all.some(([a, b]) => ![[a, b], [b, a]].some((e) => used.some((u) => u.join() === e.flat().map((v) => v.toFixed(4)).join())));
  const turned = turns(way);
  const pull = (i: number, h: number) => {
    // No piece may be level, so the other inner height of the same way is stepped over.
    const v = clamp(Math.round(h * 4) / 4, 0.25, 2.75);
    if (v !== inner[i ^ 1]) shape(inner.map((w, j) => (j === i ? v : w)));
  };
  const step = (i: number, d: number) => pull(i, inner[i] + d / 4 === inner[i ^ 1] ? inner[i] + d / 2 : inner[i] + d / 4);
  return (
    <>
      <p>Shape the mountain at the four places between foot and summit.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.inner.join() === inner.join())} on={(i) => shape(GIVEN[i].inner)} label="A mountain to begin with" />
      <div className="duo duo--wide climb">
        <svg ref={svg} viewBox="0 0 690 310" className="art art--square" role="group" aria-label="The mountain and the two climbers">
          <path className="climb__level" d={`M0 ${Y(at(ways[0], now[0]))}H690`} />
          {([0, 1] as const).map((who) => (
            <path key={who} className="climb__way" d={`M${ways[who].map((h, s) => `${X(who, s)} ${Y(h)}`).join("L")}`} />
          ))}
          {inner.map((h, i) => {
            const who = i < 2 ? 0 : 1;
            return <Grip key={i} svg={svg} x={X(who, (i % 2) + 1)} y={Y(h)} now={h} min={0.25} max={2.75} kind="b" label={`Height of the ${who ? "second" : "first"} way at ${(i % 2) + 1}`} move={(_, y) => pull(i, (FOOT - y) / UP)} nudge={(d) => step(i, d)} />;
          })}
          {([0, 1] as const).map((who) => (
            <circle key={who} className="climb__who" cx={X(who, now[who])} cy={Y(at(ways[who], now[who])) - 9} r={9} />
          ))}
        </svg>
        <svg viewBox="0 0 340 340" className="art art--square" role="img" aria-label="All pairs of places at the same height, and the pair of the two climbers">
          <path className="climb__square" d={`M20 20H320V320H20Z`} />
          <path className="climb__roads" d={all.map(([a, b]) => `M${Q(a[0])} ${340 - Q(a[1])}L${Q(b[0])} ${340 - Q(b[1])}`).join("")} />
          <path className="climb__walk" d={`M${way.map(([s, t]) => `${Q(s)} ${340 - Q(t)}`).join("L")}`} />
          <circle className="climb__who" cx={Q(now[0])} cy={340 - Q(now[1])} r={10} />
        </svg>
      </div>
      <p>
        They have done <Scrub value={part} min={0} max={100} px={4} label="How much of the walk is done, in hundredths" show={(v) => `${v} hundredths`} on={go} /> of their walk. The two are one point in the square.
      </p>
      <div className="duo__say" aria-live="polite" style={{ "--say": "5.5em" } as React.CSSProperties}>
        <p className="big">
          They meet on the summit. The first climber {turning(turned[0])}, the second {turning(turned[1])}.
        </p>
        <p>{island ? "The thin lines are pairs at the same height too. They do not belong to this walk." : "The walk uses all pairs at the same height."}</p>
      </div>
    </>
  );
}
