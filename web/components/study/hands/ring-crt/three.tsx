"use client";

import { Choose, Scrub, kept } from "../kit";
import { gcd, mod, upTo } from "../ring-quotient/integers";
import { coprime, lcmAll, meetAll, weight } from "./remainders";
import "../ring-quotient/cells.css";

/** The reader's three moduli, and the remainders they want. */
const own = kept({ m: [6, 10, 15], r: [2, 3, 2] });
const GIVEN = [
  [6, 10, 15],
  [3, 5, 7],
  [4, 5, 6],
  [2, 9, 25],
];
const PAIRS = [
  [0, 1],
  [0, 2],
  [1, 2],
];
const names = ["first", "second", "third"];
const TRI = [
  [200, 40],
  [60, 240],
  [340, 240],
];

/** Three moduli of the reader: how many lists of remainders occur (`lists`), and a number for each place (`weights`). */
export default function Three({ show = "lists" }: { show?: "lists" | "weights" }) {
  const { m, r } = own.use();
  const [all, l] = [m[0] * m[1] * m[2], lcmAll(m)];
  const free = coprime(m);
  const size = (k: number, to: number) => own.set({ m: m.map((v, j) => (j === k ? to : v)) });
  const scrubs = upTo(3).map((k) => <Scrub key={k} value={m[k]} min={1} max={25} label={`The ${names[k]} modulus`} on={(v) => size(k, v)} />);
  const head = (
    <>
      <p>
        {show === "lists" ? "I divide by" : "Your three moduli are"} {scrubs[0]}, {show === "lists" && "by "}{scrubs[1]} and {show === "lists" && "by "}{scrubs[2]}.
      </p>
      <Choose names={GIVEN.map((g) => g.join(", "))} at={GIVEN.findIndex((g) => g.join() === m.join())} on={(i) => own.set({ m: GIVEN[i] })} label="Three moduli to begin with" />
    </>
  );
  if (show === "lists")
    return (
      <>
        {head}
        <div className="duo">
          <svg viewBox="0 0 400 290" className="art art--square" role="img" aria-label={PAIRS.map(([i, j]) => `${m[i]} and ${m[j]} have the greatest common divisor ${gcd(m[i], m[j])}`).join("; ")}>
            {PAIRS.map(([i, j]) => {
              const g = gcd(m[i], m[j]);
              const [[x1, y1], [x2, y2]] = [TRI[i], TRI[j]];
              return (
                <g key={`${i}${j}`}>
                  <path d={`M${x1} ${y1}L${x2} ${y2}`} className={g > 1 ? "hop hop-b" : "guide"} />
                  <circle cx={(x1 + x2) / 2} cy={(y1 + y2) / 2} r={19} style={{ fill: "var(--field)" }} />
                  <text x={(x1 + x2) / 2} y={(y1 + y2) / 2 + 7} className="sym">
                    {g}
                  </text>
                </g>
              );
            })}
            {TRI.map(([x, y], k) => (
              <g key={k}>
                <circle cx={x} cy={y} r={29} className="dot-a" />
                <text x={x} y={y + 9} className="cap sym--on">
                  {m[k]}
                </text>
              </g>
            ))}
          </svg>
          <div className="duo__say" aria-live="polite" style={{ "--say": "10em" } as React.CSSProperties}>
            <p className="big">{free ? `All ${all === 1 ? "lists occur, for there is only one" : `${all} lists of remainders occur`}.` : `${l} of the ${all} lists occur, one in ${all / l}.`}</p>
            <p>
              The number {l} is the first one after 0 that all three divide. So the numbers from 0 to {l - 1} have different lists, and then the lists come again.
            </p>
            <p>{free ? "On each side of the triangle stands 1." : gcd(gcd(m[0], m[1]), m[2]) === 1 ? "All three together have no common factor besides 1, and still it is not enough." : `Even all three together have the common factor ${gcd(gcd(m[0], m[1]), m[2])}.`}</p>
          </div>
        </div>
      </>
    );
  const e = upTo(3).map((k) => weight(m, k));
  const w = r.map((v, k) => Math.min(v, m[k] - 1));
  const x = meetAll(m, w);
  const sum = e.every((v) => v !== null) ? w.reduce((t, v, k) => t + v * e[k]!, 0) : null;
  const lacking = upTo(3).filter((k) => e[k] === null);
  return (
    <>
      {head}
      <div className="places" style={{ gridTemplateColumns: "minmax(0, 1.4fr) repeat(3, minmax(0, 1fr))" } as React.CSSProperties}>
        <span className="places__name">number</span>
        {m.map((n, k) => (
          <span key={k} className="places__name">
            by {n}
          </span>
        ))}
        {upTo(3).map((k) => [
          <span key={`e${k}`} data-on={e[k] === null ? "none" : undefined}>
            {e[k] ?? "none"}
          </span>,
          ...m.map((n, j) => (
            <span key={`${k}${j}`} data-on={j === k ? "full" : undefined}>
              {j === k ? mod(1, n) : 0}
            </span>
          )),
        ])}
        <span data-on={x === null ? "none" : "part"}>{x ?? "none"}</span>
        {m.map((n, k) => (
          <span key={`r${k}`} data-on="part">
            <Scrub value={w[k]} min={0} max={n - 1} label={`The ${names[k]} remainder`} on={(v) => own.set({ r: r.map((o, j) => (j === k ? v : o)) })} />
          </span>
        ))}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "8em" } as React.CSSProperties}>
        <p className="big">{sum !== null ? `${w.map((v, k) => `${v} · ${e[k]}`).join(" + ")} = ${sum}` : lacking.length === 3 ? "None of the three numbers exists." : `For ${lacking.map((k) => m[k]).join(" and ")} there is no such number.`}</p>
        <p>
          {sum !== null
            ? `${sum === x ? "It" : `This leaves the same remainders as ${x}, and it`} has the remainders of the last row. Pull at them: the three numbers above stay as they are.`
            : lacking
                .slice(0, 1)
                .map((k) => {
                  const j = upTo(3).find((i) => i !== k && gcd(m[i], m[k]) > 1)!;
                  return `A number that is 0 on division by ${m[j]} is a multiple of ${gcd(m[j], m[k])}, and one that is 1 on division by ${m[k]} is not.`;
                })
                .join("")}
        </p>
        {sum === null && <p>{x === null ? "And the remainders of the last row do not occur together." : `The remainders of the last row do occur together all the same: ${x} has them.`}</p>}
      </div>
    </>
  );
}
