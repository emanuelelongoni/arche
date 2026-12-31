"use client";

import { useRef, useState, type CSSProperties } from "react";
import { Choose, Grip, Scrub } from "../kit";
import { clamp } from "../numbers";
import { hours, onLine, prime, shared, turn, turns, type Place } from "./hours";
import { and, count } from "./parts";

const GIVEN = [3, 5, 2, 10, 13];
const W = 420;
const name = ([a, b]: Place) => (b === 0 ? `${a}` : `${a ? `${a} + ` : ""}${b === 1 ? "" : b}i`);

function Says({ n }: { n: number }) {
  const c = turns(n);
  if (n === 1) return <p className="big">One hour, one element. There is nothing to turn.</p>;
  if (!c.length)
    return (
      <>
        <p className="big">On {n} hours nothing can be a quarter turn.</p>
        <p>
          No hour has the square −1. So room had to be made, and there are {n * n} elements now. {prime(n) ? "Here one may even divide by each of them except 0." : ""}
        </p>
      </>
    );
  if (c.length === 1)
    return (
      <>
        <p className="big">Only 1 has the square −1, because −1 = 1.</p>
        <p>
          On the dark elements <i>i</i> does nothing at all. The other two are exchanged, and they are no second line.
        </p>
      </>
    );
  const both = shared(c[0], c[1], n);
  return (
    <>
      <p className="big">
        The squares of {and(c)} are −1.
      </p>
      <p>
        On the dark elements <i>i</i> acts as {c[0]}, on the green ones as {c[1]}.{" "}
        {both === 1
          ? `Only 0 is of both kinds. So the ${n * n} elements are the sums of one dark and one green, each in one way.`
          : `But ${both} elements are of both kinds, for ${c[0]} times ${n / both} is the same hour as ${c[1]} times ${n / both}. So the sums of one dark and one green make only ${(n * n) / both} of the ${n * n} elements.`}
      </p>
    </>
  );
}

/** The clock with n hours, after room has been made for a quarter turn: all a + bi, and the elements on which i acts as an hour. */
export default function Room() {
  const [n, setN] = useState(5);
  const [at, setAt] = useState<Place>([2, 1]);
  const svg = useRef<SVGSVGElement>(null);
  const step = W / Math.max(n, 3);
  const x0 = (W - (n - 1) * step) / 2;
  const xy = ([a, b]: Place) => [Math.round((x0 + a * step) * 100) / 100, Math.round((W - x0 - b * step) * 100) / 100];
  const p: Place = [Math.min(at[0], n - 1), Math.min(at[1], n - 1)];
  const c = turns(n);
  const trail = [p, turn(p, n), turn(turn(p, n), n), turn(turn(turn(p, n), n), n)];
  const put = (a: number, b: number) => setAt([clamp(a, 0, n - 1), clamp(b, 0, n - 1)]);
  const round = trail.findIndex((q, i) => i > 0 && q.join() === p.join());
  const steps = round < 0 ? 4 : round;
  const size = Math.min(8, step / 4.5);
  return (
    <>
      <p>
        A clock with <Scrub value={n} min={1} max={13} px={26} label="Hours of the clock" on={setN} /> {n === 1 ? "hour" : "hours"}, and all <i>a</i> + <i>bi</i> with <i>a</i> to the right and <i>b</i> upwards. Move the large point, and <i>i</i> turns it.
      </p>
      <Choose names={GIVEN.map((g) => `${g} hours`)} at={GIVEN.indexOf(n)} on={(i) => setN(GIVEN[i])} label="A clock to begin with" />
      <div className="duo">
        <svg ref={svg} viewBox={`-14 -14 ${W + 28} ${W + 28}`} className="art art--square" role="group" aria-label={`The ${n * n} elements a + bi`} style={{ maxWidth: 460 }}>
          {trail.slice(0, steps).map((q, i) => {
            const [u, v] = [xy(q), xy(turn(q, n))];
            return steps > 1 && <path key={i} d={`M${u.join(" ")}L${v.join(" ")}`} className="goal" />;
          })}
          {hours(n * n).map((k) => {
            const q: Place = [k % n, Math.floor(k / n)];
            const on = c.map((d) => onLine(q, d, n));
            const [x, y] = xy(q);
            return <circle key={k} cx={x} cy={y} r={on.some(Boolean) ? size + 1.5 : size * 0.6} className={on[0] && on[1] ? "hour-both" : on[0] ? "hour-on" : on[1] ? "dot-a" : "hour"} />;
          })}
          {trail.slice(1, steps).map((q, i) => (
            <circle key={`t${i}`} cx={xy(q)[0]} cy={xy(q)[1]} r={size + 6} className="goal" />
          ))}
          <Grip svg={svg} x={xy(p)[0]} y={xy(p)[1]} now={p[0] + n * p[1]} min={0} max={n * n - 1} says={name(p)} kind="b" label="The element" move={(x, y) => put(Math.round((x - x0) / step), Math.round((W - x0 - y) / step))} nudge={(d, up) => (up ? put(p[0], p[1] + d) : put(p[0] + d, p[1]))} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "16em" } as CSSProperties}>
          <Says n={n} />
          <p>{steps === 1 ? `Your ${name(p)} stays where it is.` : `Your ${name(p)} goes to ${name(trail[1])} and is back after ${count(steps, "step")}.`}</p>
        </div>
      </div>
    </>
  );
}
