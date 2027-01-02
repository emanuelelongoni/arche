"use client";

import { Choose, kept } from "../kit";
import { Say, and } from "../ring-shared/parts";
import { angle } from "./points";
import "./circle.css";

/** How often each of eight points of the circle is in the list, and last a pair beside the circle. */
const own = kept({ i: [1, 0, 1, 0, 1, 0, 0, 0, 0], j: [1, 0, 0, 0, 0, 0, 0, 0, 1] });
const GIVEN = [
  { name: "three points, and one", i: [1, 0, 1, 0, 1, 0, 0, 0, 0], j: [1, 0, 0, 0, 0, 0, 0, 0, 1] },
  { name: "nothing in common", i: [1, 0, 0, 0, 1, 0, 0, 0, 0], j: [0, 0, 1, 0, 0, 0, 1, 0, 0] },
  { name: "twice the same point", i: [0, 0, 1, 0, 0, 0, 0, 0, 0], j: [0, 0, 1, 0, 0, 0, 0, 0, 0] },
];
const [C, R] = [100, 62];
/** The ray of the pair beside the circle, between two of the eight points. */
const RAY = Math.PI / 8;
const spot = (k: number, r = R) => {
  const a = k === 8 ? RAY : angle(3 * k);
  return [C + r * Math.cos(a), C - r * Math.sin(a)].map((x) => Number(x.toFixed(2)));
};
const where = (k: number) => (k === 8 ? "the pair beside the circle" : `${45 * k}°`);
const TIMES = ["", "", " twice", " three times", " four times"];
const said = (l: number[]) => and(l.flatMap((n, k) => (n ? [`${where(k)}${TIMES[n]}`] : [])));

function Ring({ list, name, on }: { list: number[]; name: string; on?: (k: number) => void }) {
  return (
    <figure>
      <svg viewBox="0 0 200 200" className="art art--square" role={on ? "group" : "img"} aria-label={`${name}: ${said(list) || "the empty list"}`}>
        <circle cx={C} cy={C} r={R} className="axis" />
        {list.map((n, k) => {
          const dots = Array.from({ length: n }, (_, q) => q);
          const beads =
            k < 8
              ? dots.map((q) => <circle key={q} cx={spot(k, R + 15 * (q - (n - 1) / 2))[0]} cy={spot(k, R + 15 * (q - (n - 1) / 2))[1]} r={7} className="bar" />)
              : dots.flatMap((q) => [0.72, 1 / 0.72].map((s) => <circle key={`${q}${s}`} cx={spot(8, R * s)[0] - 5 * q} cy={spot(8, R * s)[1] + 11 * (q - (n - 1) / 2)} r={5} className="bar" style={{ fill: "var(--other)" }} />));
          if (!on) return <g key={k}>{beads}</g>;
          return (
            <g key={k} role="button" tabIndex={0} aria-label={`${name}: ${where(k)}, now ${["not in the list", "once", "twice"][n]}`} onClick={() => on(k)} onKeyDown={(e) => (e.key === "Enter" || e.key === " ") && (e.preventDefault(), on(k))}>
              {k < 8 ? <circle cx={spot(k)[0]} cy={spot(k)[1]} r={20} className="hit" /> : <circle cx={spot(8, R * 1.6)[0]} cy={spot(8, R * 1.6)[1]} r={16} className="hit" />}
              {!n && (k < 8 ? <circle cx={spot(k)[0]} cy={spot(k)[1]} r={4} className="axis" /> : [0.72, 1 / 0.72].map((s) => <circle key={s} cx={spot(8, R * s)[0]} cy={spot(8, R * s)[1]} r={3} className="axis" />))}
              {beads}
            </g>
          );
        })}
      </svg>
      <figcaption>
        <i>{name}</i>
      </figcaption>
    </figure>
  );
}

/** Two ideals as lists of points, their product and their sum. `one` asks which of the four have a single generator. */
export default function OwnLists({ show = "lists" }: { show?: "lists" | "one" }) {
  const { i, j } = own.use();
  const both = i.map((n, k) => n + j[k]);
  const shared = i.map((n, k) => Math.min(n, j[k]));
  const next = (key: "i" | "j") => (k: number) => own.set({ [key]: own.now()[key].map((n, q) => (q === k ? (n + 1) % 3 : n)) });
  const size = (l: number[]) => l.slice(0, 8).reduce((a, b) => a + b, 0);
  const none = shared.every((n) => !n);
  const odd = (l: number[]) => size(l) % 2 === 1;
  const line = (name: string, l: number[]) => `${name}: ${size(l)}, ${odd(l) ? "no" : "yes"}`;
  return (
    <>
      <p>
        {show === "lists" ? "Two ideals of your own. Touch a place of the first two circles once or twice to put it into the list. The orange dots are a pair beside the circle." : "Your two ideals again. Which of the four have a single generator?"}
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.i.join() === i.join() && g.j.join() === j.join())} on={(k) => own.set({ i: GIVEN[k].i, j: GIVEN[k].j })} label="Two ideals to begin with" />
      <div className="rings">
        <Ring name="I" list={i} on={next("i")} />
        <Ring name="J" list={j} on={next("j")} />
        <Ring name="IJ" list={both} />
        <Ring name="I + J" list={shared} />
      </div>
      <Say high="8em">
        {show === "lists" ? (
          <>
            <p className="big">{none ? "I + J is the whole ring." : "I + J is not the whole ring."}</p>
            <p>
              {none
                ? "Nothing is common to the two lists. So 1 is a function in I plus a function in J."
                : `Its functions other than 0 are all those that are 0 at ${said(shared)}. ${size(shared) ? "" : "On the circle nothing is common, and still something is."}`}
            </p>
            <p>
              For <i>IJ</i> the two lists are put together{both.some((n) => n) ? `: ${said(both)}` : ", and both are empty"}.
            </p>
          </>
        ) : (
          <>
            <p className="big">{odd(i) && odd(j) ? "Neither I nor J has one generator, and their product has one." : odd(i) || odd(j) ? `${odd(i) ? "J" : "I"} has one generator, and ${odd(i) ? "I" : "J"} and the product have none.` : "I, J and their product have one generator each."}</p>
            <p>The points on the circle, and whether their number is even: {[line("I", i), line("J", j), line("IJ", both), line("I + J", shared)].join("; ")}.</p>
            <p>A pair beside the circle has a function of its own, so it changes nothing. Touch a point of I: the answer for I changes, and so does the one for IJ.</p>
          </>
        )}
      </Say>
    </>
  );
}
