"use client";

import { useRef } from "react";
import { Choose, Grip, Scrub, kept, signed } from "../kit";
import { clamp } from "../numbers";
import { Cut, count, sum } from "./parts";
import { books, euclid, gcd } from "./whole";
import "./division.css";

/** The reader's two numbers, what they want to reach, and how often the way back to 0 is added. */
const own = kept({ a: 45, b: 33, c: 78, k: 0, laid: false });
const GIVEN = [
  { name: "45 and 33", a: 45, b: 33 },
  { name: "coprime", a: 34, b: 21 },
  { name: "one divides the other", a: 48, b: 12 },
  { name: "one is 0", a: 30, b: 0 },
];
const [A, B, S] = [60, 40, 9];

/** Two numbers of the reader's own: the divisions and the last square (`steps`), and the books, from which the reader goes through the ways to a number (`books`). */
export default function OwnPair({ show = "steps" }: { show?: "steps" | "books" }) {
  const { a, b, c, k, laid } = own.use();
  const svg = useRef<SVGSVGElement>(null);
  const d = gcd(a, b);
  const put = (x: number, y: number) => own.set({ a: clamp(Math.round(x), 1, A), b: clamp(Math.round(y), 0, B), k: 0 });
  const pick = (
    <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.a === a && g.b === b)} on={(i) => own.set({ a: GIVEN[i].a, b: GIVEN[i].b, k: 0 })} label="Two numbers to begin with" />
  );
  if (show === "books") {
    const lines = books(a, b);
    // The marked line of the books, as often as it takes to reach c, and then k times the way back to 0.
    const line = lines[lines.length - 2];
    const back = lines[lines.length - 1];
    const s = b && c % d === 0 ? { x: (line.x * c) / d + k * back.x, y: (line.y * c) / d + k * back.y } : null;
    return (
      <>
        <p>
          Your numbers <Scrub value={a} min={1} max={A} px={8} label="The first number" on={(v) => put(v, b)} /> and <Scrub value={b} min={0} max={B} px={8} label="The second number" on={(v) => put(a, v)} />, and the books beside them. What do you want to reach? <Scrub value={c} min={-60} max={300} px={5} label="The number to be reached" on={(v) => own.set({ c: v })} />
        </p>
        {pick}
        <div className="duo">
          <div className="nt-keep" style={{ "--keep": "18em" } as React.CSSProperties}>
            <div className="nt-books" style={{ gridTemplateColumns: "repeat(3, auto)" }}>
              <span data-head="">number</span>
              <span data-head="">times {a}</span>
              <span data-head="">times {b}</span>
              {lines.map((l, i) =>
                [l.n, l.x, l.y].map((v, j) => (
                  <span key={`${i} ${j}`} data-on={(b ? i === lines.length - 2 : i === 0) || undefined}>
                    {signed(v)}
                  </span>
                )),
              )}
            </div>
          </div>
          <div className="duo__say" aria-live="polite" style={{ "--say": "14.5em" } as React.CSSProperties}>
            {!b ? (
              <>
                <p className="big">{c % a ? `${signed(c)} cannot be reached.` : `${signed(c)} is reached.`}</p>
                <p>With 0 as the second number there is nothing to divide by. Steps of length 0 lead nowhere, so only the multiples of {a} are reached.{c % a ? "" : " Then y may be any integer."}</p>
              </>
            ) : s ? (
              <>
                <p className="big">
                  {signed(c)} = {sum(s.x, a, s.y, b)}.
                </p>
                <p>
                  The marked line reaches {d}, so take it {c === d ? "once" : `${signed(c / d)} times`}. Then add the way back ({signed(back.x)}, {signed(back.y)}) <Scrub value={k} min={-320} max={320} px={6} label="How often the way back is added" on={(v) => own.set({ k: v })} /> {k === 1 ? "time" : "times"}.
                </p>
                <p>{s.x >= 0 && s.y >= 0 ? "Neither number is negative: no change is needed." : s.x < 0 && s.y < 0 ? "Both numbers are negative." : "One number is negative: in this way change is needed."}</p>
              </>
            ) : (
              <>
                <p className="big">{signed(c)} cannot be reached.</p>
                <p>
                  Whatever is reached from {a} and {b} is a multiple of {d}. The nearest numbers on both sides that you can reach are {signed(Math.floor(c / d) * d)} and {signed(Math.ceil(c / d) * d)}.
                </p>
              </>
            )}
          </div>
        </div>
      </>
    );
  }
  const steps = euclid(a, b);
  const room = laid && d > 1 && a !== b ? ` Along the sides of the rectangle there is room for exactly ${a / d} and ${b / d} of them.` : "";
  const last = a === b ? "The rectangle is a square itself." : `The last squares have the side ${d}.${room}`;
  return (
    <>
      <p>Pull the corner of the rectangle. Its sides are your two numbers.</p>
      {pick}
      <div className="duo">
        <svg ref={svg} viewBox={`-14 -14 ${A * S + 60} ${B * S + 50}`} className="art" role="group" aria-label={a === b ? `A square with the side ${a}` : b ? `A rectangle of ${a} by ${b}, cut into squares; the smallest has the side ${d}` : `A line of length ${a}`}>
          {b > 0 ? <Cut a={a} b={b} width={a * S} height={b * S} /> : <path className="goal" d={`M0 0H${a * S}`} />}
          <text x={a * S + 34} y={Math.max(6, (b * S) / 2 + 6)} className="cap">
            {b}
          </text>
          <text x={(a * S) / 2} y={b * S + 28} className="cap">
            {a}
          </text>
          <Grip svg={svg} x={a * S} y={b * S} now={a} min={1} max={A} says={`${a} by ${b}`} kind="a" label="The corner of the rectangle" move={(x, y) => put(x / S, y / S)} nudge={(k, upright) => (upright ? put(a, b - k) : put(a + k, b))} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "17em" } as React.CSSProperties}>
          <p className="big">{`Reached: ${d === 1 ? "every integer" : `the multiples of ${d}`}.`}</p>
          {steps.map((s, i) => (
            <div key={i} style={{ fontFeatureSettings: '"lnum"' }}>
              {s.a} = {s.q} · {s.b} + {s.r}
            </div>
          ))}
          <p style={{ marginTop: "0.6em" }}>
            {!b
              ? "One number is 0 already, and there is nothing to divide."
              : a < b
                ? `The first division only exchanges the two numbers. ${last}`
                : steps.length === 1
                  ? `${b} fits into ${a} exactly ${count(steps[0].q, "time")}, so one division is enough. ${last}`
                  : d === 1
                    ? "The last squares have the side 1."
                    : last}
          </p>
          {b > 0 && d > 1 && a !== b && (
            <button type="button" className="drill__link" aria-pressed={laid} onClick={() => own.set({ laid: !laid })}>
              {laid ? "Hide the count" : "Count the last squares along both sides"}
            </button>
          )}
        </div>
      </div>
    </>
  );
}
