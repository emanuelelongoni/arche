"use client";

import { Choose, Scrub, kept } from "../kit";
import { clamp } from "../numbers";
import { Cut, Frac, One, count } from "../nt-division/parts";
import { euclid, gcd } from "../nt-division/whole";
import { second, table } from "./digits";
import "../nt-division/division.css";
import "./digits.css";

/** The reader's own sheet: its two sides. */
const own = kept({ a: 50, b: 22 });
const GIVEN = [
  { name: "50 by 22", a: 50, b: 22 },
  { name: "a screen, 16 by 9", a: 16, b: 9 },
  { name: "neighbours of Fibonacci", a: 55, b: 34 },
  { name: "a square", a: 40, b: 40 },
];
const list = (d: number[]) => <One>{d.length === 1 ? `[${d[0]}]` : `[${d[0]}; ${d.slice(1).join(", ")}]`}</One>;

/** A sheet of the reader's own in three parts of the text: its squares and its shape (`cut`), the table from the front (`front`), and the digits backwards (`back`). */
export default function OwnSheet({ show = "cut" }: { show?: "cut" | "front" | "back" }) {
  const { a, b } = own.use();
  const digits = euclid(a, b).map((s) => s.q);
  const d = gcd(a, b);
  const t = table(digits);
  const { p, q } = t.at(-1)!;
  const put = (x: number, y: number) => own.set({ a: clamp(x, 1, 200), b: clamp(y, 1, Math.min(200, x)) });
  const top = (
    <>
      <p>
        {show === "cut" ? "A sheet" : "Your sheet"} of <Scrub value={a} min={1} max={200} px={6} label="The longer side" on={(v) => put(v, b)} /> by <Scrub value={b} min={1} max={a} px={6} label="The shorter side" on={(v) => put(a, v)} />.
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.a === a && g.b === b)} on={(i) => own.set({ a: GIVEN[i].a, b: GIVEN[i].b })} label="A sheet to begin with" />
    </>
  );
  if (show === "front") {
    const other = second(digits);
    const [one, two] = [digits, other].map((x) => ({ x, before: table(x).at(-2) ?? { p: 1, q: 0 } }));
    const combine = (n: { p: number; q: number }) => {
      const e = p * n.q - n.p * q;
      return <One>{e === 1 ? `${a} · ${n.q} − ${b} · ${n.p} = ${d}` : `${b} · ${n.p} − ${a} · ${n.q} = ${d}`}</One>;
    };
    return (
      <>
        {top}
        <div className="duo">
          <div className="nt-scroll nt-keep" style={{ "--keep": "7em" } as React.CSSProperties}>
            <div className="nt-pq" style={{ gridTemplateColumns: `repeat(${digits.length + 3}, auto)` }}>
              {["", "", "", ...digits].map((v, i) => (
                <span key={`a${i}`} data-head="">
                  {v}
                </span>
              ))}
              {(["p", "q"] as const).flatMap((k) =>
                [<i key={k}>{k}</i>, k === "p" ? 0 : 1, k === "p" ? 1 : 0, ...t.map((c) => c[k])].map((v, i) => (
                  <span key={`${k}${i}`} data-on={i === digits.length + 2 || undefined}>
                    {v}
                  </span>
                )),
              )}
            </div>
          </div>
          <div className="duo__say" aria-live="polite" style={{ "--say": "18em" } as React.CSSProperties}>
            <p className="big">
              In lowest terms your shape is <Frac a={p} b={q} />.
            </p>
            <p>{d === 1 ? `Your sides had no common divisor but 1 and −1, so the table ends with the sides themselves.` : `The table does not know that the sides had the common divisor ${d}. It ends with ${p} and ${q}, and never with ${a} and ${b}.`}</p>
            <p>
              The column before the last belongs to {digits.length > 1 ? list(digits.slice(0, -1)) : "no digit at all"}. It gives the greatest common divisor: {combine(one.before)}. The second name {list(two.x)} gives the other signs: {combine(two.before)}.
            </p>
          </div>
        </div>
      </>
    );
  }
  if (show === "back") {
    const back = [...digits].reverse();
    const e = table(back).at(-1)!;
    const s = Math.min(560 / p, 150 / q, 150 / e.q);
    const same = q === e.q;
    return (
      <>
        {top}
        <div className="duo">
          <svg viewBox="0 0 600 370" className="art" role="img" aria-label={`Above a sheet of ${p} by ${q}, below one of ${e.p} by ${e.q}`}>
            <Cut a={p} b={q} x={(600 - p * s) / 2} y={4} width={0} height={0} scale={s} />
            <Cut a={e.p} b={e.q} x={(600 - e.p * s) / 2} y={200} width={0} height={0} scale={s} />
          </svg>
          <div className="duo__say" aria-live="polite" style={{ "--say": "16em" } as React.CSSProperties}>
            <p className="big">
              {list(digits)} = <Frac a={p} b={q} />, and backwards {list(back)} = <Frac a={e.p} b={e.q} />.
            </p>
            <p>
              {digits.length === 1
                ? "With one digit there is nothing to turn round."
                : same
                  ? digits.join() === back.join()
                    ? "Your digits read the same from both ends, so both shapes are one."
                    : "The two shapes are one."
                  : `Both sheets are ${p} long. The same squares are counted in the opposite order, and only the width has changed.`}
            </p>
            <p>
              A strip of {count(digits.length, "cell")} with {digits.length === 1 ? digits[0] : `${digits.slice(0, -1).join(", ")} and ${digits.at(-1)}`} colours for a square can be covered in {p} {p === 1 ? "way" : "ways"}. Turn it round, and it is still {p}.
            </p>
          </div>
        </div>
      </>
    );
  }
  return (
    <>
      {top}
      <div className="duo">
        <svg viewBox="0 0 600 330" className="art" role="img" aria-label={`The sheet cut into squares: ${digits.join(", ")}`}>
          <Cut a={a} b={b} x={(600 - a * Math.min(600 / a, 330 / b)) / 2} width={600} height={330} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as React.CSSProperties}>
          <p className="big">
            The shape <Frac a={a} b={b} /> is {list(digits)}.
          </p>
          <p>
            {digits.length === 1 ? (d === a ? "One square, and nothing is left." : `One row of ${digits[0]} squares, and nothing is left.`) : `${count(digits.length, "size")} of squares, and the smallest has the side ${d}.`}{" "}
            {d === 1
              ? `A sheet of ${2 * a} by ${2 * b} gives the same digits, and so does every larger sheet of this shape.`
              : `A sheet of ${p} by ${q} gives the same digits. Hearing them, nobody can tell that yours was ${d} times as large.`}
          </p>
        </div>
      </div>
    </>
  );
}
