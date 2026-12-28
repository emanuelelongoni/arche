"use client";

import { useRef } from "react";
import { Choose, Grip, Scrub, kept } from "../kit";
import { clamp } from "../numbers";
import { Rings, Up, Written, count, list } from "./draw";
import { cycles, exchanged, gcd, order, power, shape, shuffle, upTo, type Perm } from "./perm";

/** The reader's own permutation of the places 0, …, n − 1, how many steps are done, and how many at a time. */
const own = kept<{ p: Perm; m: number; long: number }>({ p: [1, 3, 5, 0, 4, 2], m: 3, long: 2 });
const GIVEN: { name: string; p: Perm }[] = [
  { name: "two circles", p: [1, 3, 5, 0, 4, 2] },
  { name: "the shuffle of 8 cards", p: shuffle(8) },
  { name: "all move on", p: [1, 2, 3, 4, 5, 0] },
  { name: "nothing moves", p: upTo(6) },
];
const [W, TOP, LOW] = [460, 34, 190];
const spread = (i: number, n: number) => W / 2 + (i - (n - 1) / 2) * 56;

/** The permutation as arrows from each place to its new place. An arrow that is pulled changes its goal with the arrow that led there. */
function Arrows({ p, put }: { p: Perm; put: (p: Perm) => void }) {
  const svg = useRef<SVGSVGElement>(null);
  const n = p.length;
  const send = (i: number, y: number) => put(exchanged(p, i, p.indexOf(clamp(y, 0, n - 1))));
  return (
    <svg ref={svg} viewBox={`0 0 ${W} 232`} className="art art--square rings" role="group" aria-label={p.map((y, i) => `${i} goes to ${y}`).join(", ")}>
      {p.map((y, i) => {
        const [a, b] = [spread(i, n), spread(y, n)];
        const l = Math.hypot(b - a, LOW - TOP);
        const [u, v] = [(b - a) / l, (LOW - TOP) / l];
        const at = (d: number, s: number) => `${(a + u * d + v * s).toFixed(1)} ${(TOP + v * d - u * s).toFixed(1)}`;
        return <path key={i} className={y === i ? "pway pway--pale" : "pway"} d={`M${at(12, 0)}L${at(l - 6, 0)}M${at(l - 16, 6)}L${at(l - 6, 0)}L${at(l - 16, -6)}`} />;
      })}
      {upTo(n).map((i) => (
        <g key={i}>
          <text x={spread(i, n)} y={LOW + 26}>
            {i}
          </text>
          <text x={spread(i, n)} y={TOP - 16}>
            {i}
          </text>
          <Grip svg={svg} x={spread(i, n)} y={TOP} now={p[i]} kind="a" label={`Where ${i} goes`} move={(x) => send(i, Math.round((x - spread(0, n)) / 56))} nudge={(d) => send(i, p[i] + d)} />
        </g>
      ))}
    </svg>
  );
}

function Cut({ p }: { p: Perm }) {
  const all = cycles(p);
  const still = all.filter((c) => c.length < 2).flat();
  const moved = all.length - still.length;
  return (
    <>
      <p className="big">
        {moved ? <Written p={p} /> : "The identity, a product of no cycles."}
      </p>
      <p>
        {moved ? `${count(moved, "journey", "journeys")} with more than one place` : "Every journey has one place"}
        {still.length && moved ? `, and ${list(still)} ${still.length > 1 ? "stay" : "stays"} in place` : ""}. In all {count(all.length, "cycle")}, and the shape is {shape(p).join(", ")}.
      </p>
      <p>Black and white can be given to the places in 2<Up>{all.length}</Up> = {2 ** all.length} ways, so that every arrow joins equal colours.</p>
    </>
  );
}

function Order({ p, m }: { p: Perm; m: number }) {
  const all = cycles(p).filter((c) => c.length > 1);
  const lengths = [...new Set(all.map((c) => c.length))].sort((a, b) => b - a);
  const back = all.filter((c) => m % c.length === 0);
  const o = order(p);
  const longest = lengths[0] ?? 1;
  return (
    <>
      <p className="big">
        {!all.length ? "Nothing ever leaves its place." : m === 0 ? "Before the first step all are at home." : back.length === all.length ? `After ${count(m, "step")} everything is back.` : `After ${count(m, "step")} ${back.length ? `${back.length} of ${all.length} circles ${back.length > 1 ? "are" : "is"} back` : all.length > 1 ? "no circle is back" : "the circle is not back"}.`}
      </p>
      <p>
        {!all.length
          ? "The order is 1."
          : `The lengths are ${list(lengths)}, so everything is back for the first time after ${count(o, "step")}. ${o === longest ? "Here this is the length of the longest cycle." : `This is more than the longest cycle, ${longest}, because ${longest} is not a multiple of ${list(lengths.filter((l) => longest % l))}.`}`}
      </p>
    </>
  );
}

function Long({ p, m }: { p: Perm; m: number }) {
  const lengths = [...new Set(cycles(p).map((c) => c.length))].filter((l) => l > 1).sort((a, b) => b - a);
  return (
    <>
      <p className="big">
        {m} at a time: <Written p={power(p, m)} />
      </p>
      {lengths.length ? (
        lengths.map((l) => {
          const d = gcd(l, m);
          return (
            <p key={l}>
              Length {l}, and {l} and {m} have the greatest common divisor {d}. {d === 1 ? `Such a circle stays whole${m % l === 1 ? "." : ", with its places in another order."}` : d === l ? "Such a circle falls into single points." : `Such a circle falls into ${d} circles of ${l / d}.`}
            </p>
          );
        })
      ) : (
        <p>Where nothing moves, long steps change nothing.</p>
      )}
    </>
  );
}

/** One permutation in three parts of the text: its cycles (`cut`), when everything is back (`order`), and longer steps (`steps`). */
export default function Own({ show = "cut" }: { show?: "cut" | "order" | "steps" }) {
  const { p, m, long } = own.use();
  const n = p.length;
  const at = show === "steps" ? long : m;
  const size = (to: number) => {
    // Points that come in stay where they are. A point that leaves is taken out of its circle.
    let q = [...p];
    while (q.length > to) {
      const last = q.length - 1;
      q = q.map((y) => (y === last ? q[last] : y)).slice(0, last);
    }
    while (q.length < to) q.push(q.length);
    own.set({ p: q });
  };
  /** After m steps the thing that began in a place stands in another. The mark is on what began first in its circle. */
  const now = power(p, at);
  const marks = new Set(cycles(p).map((c) => now[c[0]]));
  return (
    <>
      <p>
        {show === "cut" ? "A permutation" : "Your permutation"} of <Scrub value={n} min={1} max={8} px={26} label="How many places" on={size} /> {n === 1 ? "place" : "places"}
        {show === "cut" && ". Pull a dot to where its arrow shall go. The arrow that led there takes the old goal."}
        {show === "order" && (
          <>
            , after <Scrub value={m} min={0} max={60} px={12} label="How many steps" on={(v) => own.set({ m: v })} /> {m === 1 ? "step" : "steps"}. The full dots show what began at the top of each circle.
          </>
        )}
        {show === "steps" && (
          <>
            , <Scrub value={at} min={1} max={12} px={22} label="How many steps at a time" on={(v) => own.set({ long: v })} /> {at === 1 ? "step" : "steps"} at a time. Above the single steps, below the long ones.
          </>
        )}
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.p.join() === p.join())} on={(i) => own.set({ p: GIVEN[i].p })} label="A permutation to begin with" />
      <div className="duo">
        <div>
          {show !== "steps" && <Arrows p={p} put={(q) => own.set({ p: q })} />}
          {show === "steps" && <Rings p={p} H={200} />}
          <Rings p={show === "steps" ? now : p} H={200} look={(x) => (show === "order" && marks.has(x) ? "spot--on" : "")} />
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
          {show === "cut" ? <Cut p={p} /> : show === "order" ? <Order p={p} m={at} /> : <Long p={p} m={at} />}
        </div>
      </div>
    </>
  );
}
