"use client";

import { Choose, Scrub, kept, signed } from "../kit";
import { Coefficient, at } from "./parts";
import { four, halfFails, primesOf, represent } from "./symbol";
import "../nt-division/division.css";
import "./quadratic.css";

const own = kept({ c: 7, d: 6, t: 3 });
const GIVEN = [
  { name: "7 and 6", c: 7, d: 6 },
  { name: "13 and 14", c: 13, d: 14 },
  { name: "3 and 21", c: 3, d: 21 },
  { name: "−1 and −5", c: -1, d: -5 },
];
const T = 120;

/** x² + y² = cz² + dw²: the reader looks for a value t that both halves take, place by place. */
export default function Meet() {
  const { c, d, t } = own.use();
  const left = halfFails(1, 1, t);
  const right = halfFails(c, d, t);
  const places = [...new Set([0, 2, ...primesOf(c), ...primesOf(d), ...primesOf(t)])].sort((p, q) => p - q);
  const dead = places.filter((v) => !four([1, 1, c, d], v));
  const done = !left.length && !right.length;
  const [l, r] = done ? [represent(1, 1, t), represent(c, d, t)] : [null, null];
  const row = (name: string, bad: number[]) => [
    <b key={name}>{name}</b>,
    ...places.map((v) => (
      <span key={`${name}${v}`} className="nt-mark" data-on={bad.includes(v) || undefined}>
        {bad.includes(v) ? "fails" : "·"}
      </span>
    )),
  ];
  const own4 = new Set([0, 2, ...primesOf(c), ...primesOf(d)]);
  const fresh = places.filter((v) => !own4.has(v));
  return (
    <>
      <p>
        <i>x</i>² + <i>y</i>² = <Coefficient value={c} max={30} label="The coefficient of z²" on={(c) => own.set({ c })} /> · <i>z</i>² + <Coefficient value={d} max={30} label="The coefficient of w²" on={(d) => own.set({ d })} /> · <i>w</i>². Look for a value <i>t</i> = <Scrub value={t} min={1} max={T} px={9} label="The value t" on={(t) => own.set({ t })} /> that both halves take.
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.c === c && g.d === d)} on={(i) => own.set({ c: GIVEN[i].c, d: GIVEN[i].d })} label="An equation to begin with" />
      <div className="duo">
        <div className="nt-keep" style={{ "--keep": "9em" } as React.CSSProperties}>
          <div className="nt-table" style={{ width: "100%", gridTemplateColumns: `4.2em repeat(${places.length}, minmax(0, 1fr))` }}>
            <b />
            {places.map((v) => (
              <b key={v}>{at(v)}</b>
            ))}
            {row("left", left)}
            {row("right", right)}
          </div>
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "16em" } as React.CSSProperties}>
          <p className="big">{done ? `Both halves take the value ${t}.` : dead.length ? "No t is suitable." : `${t} is not suitable.`}</p>
          {done ? (
            <>
              <p>No place forbids it, for either half. So by Legendre&#39;s theorem there are fractions.</p>
              <p>
                {l && <>{t} · {l.s}² = {l.x}² + {l.y}²</>}
                {l && r && ", and "}
                {r && (
                  <>
                    {t} · {r.s}² = {signed(c)} · {r.x}² {d < 0 ? "−" : "+"} {Math.abs(d)} · {r.y}²
                  </>
                )}
                {(l || r) && "."}
              </p>
            </>
          ) : dead.length ? (
            <p>
              The whole equation has only the solution zero {dead.length === 1 && !dead[0] ? "in the real numbers" : `at ${dead.map(at).join(" and ")}`}. {dead.length === 1 ? "There" : "At such a place"} one of the two rows fails for every t{t > 0 && !dead[0] && c < 0 && d < 0 ? ", because the right half is never positive" : ""}.
            </p>
          ) : (
            <p>
              The left half fails at {left.length ? left.map(at).join(", ") : "no place"}, the right half at {right.length ? right.map(at).join(", ") : "no place"}. At each place there is a suitable number, but it has to be the same one everywhere.
            </p>
          )}
          <p>
            {fresh.length === 1 && !dead.length
              ? `${fresh[0]} is a new prime. ${left.includes(fresh[0]) || right.includes(fresh[0]) ? "It is in order as soon as all other places are." : "At its own place it does no harm here."}`
              : "Each row has an even number of failures. So one never misses by a single place."}
          </p>
        </div>
      </div>
    </>
  );
}
