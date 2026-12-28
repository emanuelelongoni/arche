"use client";

import { useState, type KeyboardEvent } from "react";
import { Choose, Scrub, kept } from "../kit";
import { Fr, Say } from "../prob-shared/parts";
import { freedom, shortest, square, together, walked, type Plan, type Weights } from "./plan";

const own = kept<{ plan: Plan }>({ plan: [[1, 0], [1, 1], [1, 0], [1, -1]] });
const GIVEN: { name: string; plan: Plan }[] = [
  { name: "first, then both", plan: [[1, 0], [1, 1], [1, 0], [1, -1]] },
  { name: "one at a time", plan: [[1, 0], [0, 1], [1, 0], [0, 1]] },
  { name: "sum and difference", plan: [[1, 1], [1, -1], [1, 0], [0, 1]] },
  { name: "always together", plan: [[1, 1], [1, 1], [1, 1], [1, 1]] },
];
const NAMES = ["first", "second"];
const Sigma = ({ w }: { w: Weights }) => {
  const { n, d } = square(w);
  return (
    <span style={{ whiteSpace: "nowrap" }}>
      {n === d ? "" : <Fr n={n} d={d} />} <i>σ</i>²
    </span>
  );
};
const List = ({ w }: { w: Weights }) => (
  <span style={{ whiteSpace: "nowrap" }}>
    (
    {w.num.map((x, i) => {
      let [a, b] = [Math.abs(x), w.den];
      while (b) [a, b] = [b, a % b];
      return (
        <span key={i}>
          {i > 0 && ", "}
          <Fr n={x / a} d={w.den / a} />
        </span>
      );
    })}
    )
  </span>
);

/** What the weights calculate, as a sum of the results. */
const Formula = ({ w }: { w: Weights }) => (
  <span style={{ whiteSpace: "nowrap" }}>
    {w.num
      .map((x, i) => ({ x, i }))
      .filter(({ x }) => x)
      .map(({ x, i }, k) => (
        <span key={i}>
          {k ? (x < 0 ? " − " : " + ") : x < 0 && "−"}
          {Math.abs(x) !== w.den && <Fr n={Math.abs(x)} d={w.den} />}
          <i>Y</i>
          <sub>{i + 1}</sub>
        </span>
      ))}
  </span>
);

/** A stone that moves on at each press: left pan, right pan, beside the balance. */
function Stone({ row, i, at, x, y, move }: { row: number; i: 0 | 1; at: number; x: number; y: number; move: () => void }) {
  return (
    <g
      className={i ? "pb-stone pb-stone--b" : "pb-stone"}
      role="button"
      tabIndex={0}
      transform={`translate(${x} ${y})`}
      aria-label={`Weighing ${row + 1}, ${NAMES[i]} stone: ${at > 0 ? "left pan" : at < 0 ? "right pan" : "not used"}`}
      onClick={move}
      onKeyDown={(e: KeyboardEvent) => {
        if (e.key !== "Enter" && e.key !== " ") return;
        e.preventDefault();
        move();
      }}
    >
      <circle r={29} className="hit" />
      <circle r={19} className={i ? "dot-b" : "dot-a"} />
      <text y={7}>{i + 1}</text>
    </g>
  );
}

function Alone({ plan }: { plan: Plan }) {
  const both = together(plan);
  const w = [shortest(plan, 0), shortest(plan, 1)];
  if (both)
    return (
      <>
        <p className="big">Neither weight can be found.</p>
        <p>
          Every weighing that uses the stones shows only their {both > 0 ? "sum" : "difference"}. One gram more in the first stone and one gram {both > 0 ? "less" : "more"} in the second would change nothing.
        </p>
      </>
    );
  if (!w[0] && !w[1])
    return (
      <>
        <p className="big">The balance is empty.</p>
        <p>It shows two errors, and nothing about the stones.</p>
      </>
    );
  return (
    <>
      <p className="big">
        {w.map((x, i) => (
          <span key={i} style={{ display: "block" }}>
            {i ? "Second" : "First"} stone: {x ? <Sigma w={x} /> : "nothing"}
          </span>
        ))}
      </p>
      {w[0] && w[1] ? (
        <p>
          Take <Formula w={w[0]} /> for the first stone and <Formula w={w[1]} /> for the second.{" "}
          {(() => {
            const [a, b] = w.map((x) => square(x!).n / square(x!).d);
            return a < 1 && b < 1 ? "Both are better than with one stone at a time." : a === 1 && b === 1 ? "Each is as sure as with one stone at a time." : a > 1 || b > 1 ? `The ${NAMES[a > 1 ? 0 : 1]} stone has two errors to bear, and it is less sure than if it is weighed alone.` : "";
          })()}
        </p>
      ) : (
        <p>The {NAMES[w[0] ? 1 : 0]} stone was never on the balance.</p>
      )}
    </>
  );
}

function Shortest({ plan }: { plan: Plan }) {
  const [t, walk] = useState(0);
  const [w, v, d] = [shortest(plan, 0), shortest(plan, 1), freedom(plan)];
  if (!w || !v)
    return (
      <>
        <p className="big">{together(plan) ? "No list is unbiased." : `The ${w ? "second" : v ? "first" : "first and the second"} stone was never used.`}</p>
        <p>{together(plan) ? `Only the ${together(plan)! > 0 ? "sum" : "difference"} of the two weights enters your results. No list of weights has the product 1 with one column and 0 with the other.` : "A column of zeros has the product 1 with no list."}</p>
      </>
    );
  const now = d ? walked(w, d, t) : w;
  return (
    <>
      <p>
        Shortest list for the first stone: <List w={w} />, with the variance <Sigma w={w} />. For the second: <List w={v} />, with <Sigma w={v} />.
      </p>
      {d ? (
        <p>
          Now leave the shortest list for the first stone by <Scrub value={t} min={-4} max={4} px={26} label="Steps away from the shortest list" on={walk} /> {Math.abs(t) === 1 ? "step" : "steps"}: <List w={now} />.{" "}
          {t ? (
            <>
              It is still unbiased, and the variance is now <Sigma w={now} />.
            </>
          ) : (
            "Each step keeps it unbiased."
          )}
        </p>
      ) : (
        <p>Here nothing can be chosen. Two results and two unknown weights leave one unbiased list for each stone, since both weights can be found.</p>
      )}
    </>
  );
}

/** A plan for two stones: what two weighings tell (`alone`), and the shortest lists for two to four weighings (`shortest`). */
export default function OwnPlan({ show = "alone" }: { show?: "alone" | "shortest" }) {
  const { plan } = own.use();
  const [n, count] = useState(show === "alone" ? 2 : 3);
  const now = plan.slice(0, n);
  // Left, right, beside, and again from the left.
  const next = (row: number, i: number) => own.set({ plan: plan.map((r, k) => (k === row ? (r.map((x, j) => (j === i ? (x === 1 ? -1 : x === -1 ? 0 : 1) : x)) as [number, number]) : r)) });
  const same = (g: Plan) => g.slice(0, n).every((r, k) => r.join() === now[k].join());
  return (
    <>
      <p>
        {show === "alone" ? (
          "Press a stone. It goes from the left pan to the right one, then beside the balance, and back."
        ) : (
          <>
            Your plan again, now with <Scrub value={n} min={2} max={4} px={30} label="Number of weighings" on={count} /> weighings.
          </>
        )}
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => same(g.plan))} on={(i) => own.set({ plan: GIVEN[i].plan })} label="A plan to begin with" />
      <div className="duo">
        <svg viewBox={`0 0 600 ${show === "alone" ? 230 : 440}`} className="art" role="group" aria-label={`${n} weighings`}>
          {now.map((r, k) => {
            const y = 70 + k * 104;
            const spot = (i: 0 | 1) => {
              const side = r[i];
              const two = r[0] === r[1];
              return (side > 0 ? 130 : side < 0 ? 340 : 510) + (two ? (i ? 25 : -25) : 0);
            };
            return (
              <g key={k}>
                <path className="pb-pan" d={`M70 ${y}Q130 ${y + 26} 190 ${y}M280 ${y}Q340 ${y + 26} 400 ${y}M130 ${y + 13}V${y + 26}H340V${y + 13}M235 ${y + 26}V${y + 40}M210 ${y + 40}H260`} />
                {([0, 1] as const).map((i) => (
                  <Stone key={i} row={k} i={i} at={r[i]} x={spot(i)} y={r[i] ? y - 13 : y + 8} move={() => next(k, i)} />
                ))}
                <text x={18} y={y + 8} data-start="">
                  {k + 1}
                </text>
                {r.every((x) => x) && (
                  <text x={510} y={y + 14} className="num--pale">
                    beside
                  </text>
                )}
              </g>
            );
          })}
        </svg>
        <Say tall={show === "alone" ? 10.9 : 11.3} narrow={show === "alone" ? 14 : 15.8}>{show === "alone" ? <Alone plan={now} /> : <Shortest key={now.join()} plan={now} />}</Say>
      </div>
    </>
  );
}
