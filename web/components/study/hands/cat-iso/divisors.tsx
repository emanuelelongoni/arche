"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { broken, divisors, isomorphism, pairs, primes, spot } from "./orders";
import "./divisors.css";

const GIVEN = [
  [6, 8],
  [12, 18],
  [6, 35],
  [24, 30],
  [12, 16],
];
const [W, H] = [440, 390];

/** One order as a picture: upwards means "divides". `to` writes the image under each number. */
function Order({ n, to, held, pair, press }: { n: number; to?: number[]; held?: number; pair: number[]; press?: (i: number) => void }) {
  const all = divisors(n);
  const at = all.map((d) => spot(n, d));
  const xs = at.map(([x]) => x);
  const [low, wide, high] = [Math.min(...xs), Math.max(...xs) - Math.min(...xs), Math.max(1, ...at.map(([, y]) => y))];
  const [dx, dy] = [Math.min(110, 330 / (wide || 1)), Math.min(105, 320 / high)];
  const place = (i: number) => [W / 2 + (at[i][0] - low - wide / 2) * dx, H / 2 + (high / 2 - at[i][1]) * dy];
  // With three primes the numbers stand too close for a word beside them.
  const under = primes(n).length > 2;
  return (
    <svg viewBox={`0 0 ${W} ${H}`} className="art art--square divisors" role="group" aria-label={`The divisors of ${n}`}>
      {all.flatMap((a, i) =>
        all.map((b, j) => {
          if (b % a || a === b || all.some((c) => c !== a && c !== b && c % a === 0 && b % c === 0)) return null;
          const [[x1, y1], [x2, y2]] = [place(i), place(j)];
          return <path key={`${a},${b}`} className="edge" d={`M${x1} ${y1}L${x2} ${y2}`} />;
        }),
      )}
      {all.map((d, i) => (
        <g
          key={d}
          transform={`translate(${place(i).join(" ")})`}
          data-held={held === i || undefined}
          data-pair={pair.includes(d) || undefined}
          {...(press && to
            ? {
                role: "button",
                tabIndex: 0,
                "aria-label": `${d}, goes to ${to[i]}`,
                onClick: () => press(i),
                onKeyDown: (e) => {
                  if (e.key !== "Enter" && e.key !== " ") return;
                  e.preventDefault();
                  press(i);
                },
              }
            : {})}
        >
          <circle r={21} className="face" />
          <text y={6.5} className="name">
            {d}
          </text>
          {to && (
            <text x={under ? 0 : 27} y={under ? 39 : 7} className="to" data-start={under ? undefined : ""}>
              ↦ {to[i]}
            </text>
          )}
        </g>
      ))}
    </svg>
  );
}

/** The divisors of two numbers of the reader's choice, a matching of their own, and whether it is allowed there and back. */
export default function Divisors() {
  const [{ m, n, to, held }, set] = useState<{ m: number; n: number; to: number[]; held: number }>({ m: 6, n: 8, to: [1, 2, 4, 8], held: -1 });
  const [from, goal] = [divisors(m), divisors(n)];
  const start = (m: number, n: number) => set({ m, n, to: divisors(n), held: -1 });
  const fits = from.length === goal.length;
  const best = isomorphism(m, n);
  const there = fits ? broken(from, to) : null;
  const back = fits ? broken(to, from) : null;
  const press = (i: number) => {
    if (held < 0) return set({ m, n, to, held: i });
    set({ m, n, held: -1, to: to.map((v, j) => (j === i ? to[held] : j === held ? to[i] : v)) });
  };
  const [P, Q] = [pairs(m), pairs(n)];
  return (
    <>
      <p>
        The divisors of <Scrub value={m} min={1} max={60} px={9} label="The first number" on={(v) => start(v, n)} /> and those of <Scrub value={n} min={1} max={60} px={9} label="The second number" on={(v) => start(m, v)} />. A line upwards means “divides”. {fits && from.length > 1 && "To exchange the images of two numbers on the left, press one and then the other."}
      </p>
      <Choose names={GIVEN.map(([a, b]) => `${a} and ${b}`)} at={GIVEN.findIndex(([a, b]) => a === m && b === n)} on={(i) => start(GIVEN[i][0], GIVEN[i][1])} label="Two numbers to begin with" />
      <div className="duo duo--even">
        <Order n={m} to={fits ? to : undefined} held={held} pair={there ? there.map((i) => from[i]) : back ? back.map((i) => from[i]) : []} press={press} />
        <Order n={n} pair={there ? there.map((i) => to[i]) : back ? back.map((i) => to[i]) : []} />
      </div>
      <div aria-live="polite" style={{ minHeight: "10em" }}>
        {!fits ? (
          <>
            <p className="big">Not the same: not even a bijection.</p>
            <p>
              {m} has {from.length} divisors, and {n} has {goal.length}.
            </p>
          </>
        ) : (
          <>
            <p className="big">{there ? "This matching is not allowed." : back ? "It is allowed, but the way back is not." : "Allowed, there and back: the same, up to names."}</p>
            <p>
              {there
                ? `${from[there[0]]} divides ${from[there[1]]}, but ${to[there[0]]} does not divide ${to[there[1]]}.`
                : back
                  ? `${to[back[0]]} divides ${to[back[1]]}, but they come from ${from[back[0]]} and ${from[back[1]]}, and ${from[back[0]]} does not divide ${from[back[1]]}.`
                  : "Nobody who cares only about dividing can tell the two orders apart."}{" "}
              {(there || back) && best && "There is a better matching. Can you find it?"}
            </p>
            {!best && (
              <p>
                No matching will do both ways. Count the pairs in which the first divides the second: {P} for {m}, {Q} for {n}. A matching that is allowed there and back would keep this number.
              </p>
            )}
            {(there || back) && best && (
              <p className="hands__acts">
                <button type="button" className="drill__link" onClick={() => set({ m, n, to: best, held: -1 })}>
                  Show me one
                </button>
              </p>
            )}
          </>
        )}
      </div>
    </>
  );
}
