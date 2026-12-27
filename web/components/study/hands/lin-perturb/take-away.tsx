"use client";

import { Choose, Scrub, kept, signed } from "../kit";
import { dec } from "../numbers";
import { eigen, near, without, type Mat } from "./forms";
import "./take-away.css";

type Six = [number, number, number, number, number, number];
const AT = [[0, 1, 2], [1, 3, 4], [2, 4, 5]];
const GIVEN: { name: string; m: Six }[] = [
  { name: "three different numbers", m: [2, 1, 0, 1, 2, -1] },
  { name: "one number twice", m: [3, 1, 1, 3, 1, 3] },
  { name: "far apart", m: [4, 1, 0, -1, 2, -4] },
  { name: "nothing beside the diagonal", m: [3, 0, 0, 1, 0, -2] },
];
const own = kept<{ m: Six; off: number }>({ m: GIVEN[0].m, off: 1 });
export const full = (m: Six): Mat => AT.map((r) => r.map((k) => m[k]));

const short = (x: number) => (near(x, Math.round(x)) ? signed(Math.round(x)) : dec(x));

/** The reader's own symmetric matrix, from which one row and the same column are taken away. */
export default function TakeAway() {
  const { m, off } = own.use();
  const A = full(m);
  const l = eigen(A).values;
  const mu = eigen(without(A, off)).values;
  const most = Math.max(4, ...l.map(Math.abs)) * 1.12;
  const X = (v: number) => +(360 + (v / most) * 320).toFixed(1);
  const twice = near(l[0], l[1]) || near(l[1], l[2]);
  const kept_ = mu.filter((x) => l.some((y) => near(x, y)));
  return (
    <>
      <p>Change the entries. The matrix stays symmetric. Then choose the row and the column that go.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.m.join() === m.join())} on={(i) => own.set({ m: GIVEN[i].m })} label="A matrix to begin with" />
      <div className="away" role="group" aria-label="The matrix">
        {[0, 1, 2].flatMap((i) => [
          ...[0, 1, 2].map((j) => (
            <span key={`${i}${j}`} data-off={i === off || j === off || undefined} className={j < i ? "away__same" : undefined}>
              {j < i ? (
                signed(A[i][j])
              ) : (
                <Scrub value={A[i][j]} min={-5} max={5} px={18} label={`Entry in row ${i + 1}, column ${j + 1}`} on={(v) => own.set({ m: m.map((x, k) => (k === AT[i][j] ? v : x)) as Six })} />
              )}
            </span>
          )),
          <button key={`b${i}`} type="button" aria-pressed={off === i} aria-label={`Take away row and column ${i + 1}`} onClick={() => own.set({ off: i })}>
            {off === i ? "taken away" : "take away"}
          </button>,
        ])}
      </div>
      <svg viewBox="0 0 720 150" className="art away__line" role="img" aria-label={`Before: ${l.map(short).join(", ")}. After: ${mu.map(short).join(", ")}`}>
        <path className="axis" d="M20 45H700M20 105H700" />
        {mu.map((v, i) => (
          <path key={i} className="away__tie" d={`M${X(l[i])} 45L${X(v)} 105L${X(l[i + 1])} 45`} fill="none" />
        ))}
        {l.map((v, i) => (
          <circle key={i} cx={X(v)} cy={45} r={near(v, l[i - 1] ?? NaN) ? 13 : 8} className={near(v, l[i - 1] ?? NaN) ? "goal" : "dot-a"} />
        ))}
        {mu.map((v, i) => (
          <circle key={i} cx={X(v)} cy={105} r={near(v, mu[i - 1] ?? NaN) ? 13 : 7} className={near(v, mu[i - 1] ?? NaN) ? "goal" : "dot-b"} />
        ))}
        <text x={20} y={24} data-start="">
          whole
        </text>
        <text x={20} y={138} data-start="">
          part
        </text>
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6.5em" } as React.CSSProperties}>
        <p className="big">
          {short(l[0])} ≥ <b>{short(mu[0])}</b> ≥ {short(l[1])} ≥ <b>{short(mu[1])}</b> ≥ {short(l[2])}
        </p>
        <p>
          {near(l[0], l[2])
            ? "The whole has one number three times, so the part has it twice."
            : twice
              ? `The number ${short(l[1])} is there twice in the whole, so it must be there in the part. No choice of a row can remove it.`
              : kept_.length === 2
                ? near(mu[0], mu[1])
                  ? `The part has the number ${short(mu[0])} twice, and the whole has it once.`
                  : "Both numbers of the part were there before."
                : kept_.length
                  ? `The number ${short(kept_[0])} has stayed where it was. The other one lies between two old ones.`
                  : "None of the old numbers is left. Each new one lies strictly between two old ones."}
        </p>
      </div>
    </>
  );
}
