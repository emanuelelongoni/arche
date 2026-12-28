"use client";

import { Choose, Scrub, kept, signed } from "../kit";
import { count, often } from "../nt-division/parts";
import { mod } from "../nt-division/whole";
import { roots, square, start, times } from "./digits";
import "../nt-division/division.css";
import "./digits.css";

const PRIMES = [2, 3, 5, 7, 11];
/** The reader's own equation x² = c and prime p, and an approximate root a. */
const own = kept({ p: 7, c: 2, a: 3 });
const two = kept({ p: 2, c: 17, a: 1 });
const GIVEN = {
  tree: [
    { name: "x² = 2, base 7", p: 7, c: 2 },
    { name: "x² = −1, base 5", p: 5, c: -1 },
    { name: "x² = 3, base 7", p: 7, c: 3 },
    { name: "x² = 3, base 2", p: 2, c: 3 },
  ],
  shoots: [
    { name: "x² = 17, base 2", p: 2, c: 17 },
    { name: "x² = 5, base 2", p: 2, c: 5 },
    { name: "x² = 10, base 3", p: 3, c: 10 },
    { name: "x² = 9, base 3", p: 3, c: 9 },
  ],
  start: [
    { name: "x² = 17, start 1", p: 2, c: 17, a: 1 },
    { name: "x² = 5, start 1", p: 2, c: 5, a: 1 },
    { name: "x² = 36, start 15", p: 3, c: 36, a: 15 },
    { name: "x² = 10, start 8", p: 3, c: 10, a: 8 },
  ],
};
const DEPTH = 6;
const [W, H] = [600, 390];

function Tree({ p, c }: { p: number; c: number }) {
  const t = roots(c, p, DEPTH);
  // Every root gets a place in the row of its power: sorted by its digits, the last digit first.
  const key = (r: number, i: number) => {
    let k = 0;
    for (let j = 0; j <= i; j++) k = k * p + (Math.floor(r / p ** j) % p);
    return k;
  };
  // So many roots that they cannot be drawn: then the picture ends before.
  const rows = t.slice(0, t.findIndex((l) => l.length > 40) < 0 ? DEPTH : t.findIndex((l) => l.length > 40)).map((l, i) => [...l].sort((u, v) => key(u.r, i) - key(v.r, i)));
  const x = (i: number, r: number) => {
    const n = rows[i].findIndex((s) => s.r === r);
    return Number((W / 2 + (n - (rows[i].length - 1) / 2) * Math.min(130, 480 / rows[i].length)).toFixed(1)) + 26;
  };
  const y = (i: number) => H - 28 - i * 60;
  return (
    <svg viewBox={`0 0 ${W} ${H}`} className="art" role="img" aria-label={t.map((l, i) => `${count(l.length, "root")} modulo ${p ** (i + 1)}`).join(", ")}>
      {rows.map((l, i) => (
        <g key={i}>
          <text x={0} y={y(i) + 6} data-start="" className="num--pale">
            modulo {p ** (i + 1)}
          </text>
          {l.map((s) => (
            <g key={s.r}>
              {s.parent !== null && <path className="nt-shoot" data-on={s.lives || undefined} d={`M${x(i - 1, s.parent)} ${y(i - 1)}L${x(i, s.r)} ${y(i)}`} />}
            </g>
          ))}
        </g>
      ))}
      {rows.map((l, i) =>
        l.map((s) => {
          const [u, v] = [x(i, s.r), y(i)];
          return (
            <g key={`${i} ${s.r}`}>
              {s.lives ? <circle cx={u} cy={v} r={l.length > 24 ? 4 : 7} className="dot-a" /> : <path className="nt-dead" d={`M${u - 6} ${v - 6}l12 12m0 -12l-12 12`} />}
              {l.length <= 8 && (
                <text x={u + 14} y={v - 8} data-start="" className="nt-halo">
                  {s.r}
                </text>
              )}
            </g>
          );
        }),
      )}
    </svg>
  );
}

function Verdict({ p, c }: { p: number; c: number }) {
  const t = roots(c, p, DEPTH);
  const [v, yes] = [times(c, p), square(c, p)];
  const none = t.findIndex((l) => !l.length);
  if (!c)
    return (
      <>
        <p className="big">Among the {p}-adic integers only 0 has the square 0.</p>
        <p>The other roots are roots only modulo a power of {p}. The square of such an integer is divisible by this power, but it is not 0.</p>
      </>
    );
  if (!yes)
    return (
      <>
        <p className="big">
          {signed(c)} is no square of a {p}-adic integer.
        </p>
        <p>{none === 0 ? `Already the last digit is impossible: ${mod(c, p)} is not a square modulo ${p}.` : none > 0 ? `There ${t[none - 1].length === 1 ? "is a root" : "are roots"} modulo ${p ** none}, and none modulo ${p ** (none + 1)}. ${none === 1 ? "The first step looked right." : `The first ${none} steps looked right.`}` : "All shoots die in the end."}</p>
      </>
    );
  return (
    <>
      <p className="big">There are exactly two such numbers, x and −x.</p>
      <p>
        {p > 2 && v === 0
          ? `Once the last digit is chosen, every further digit is forced. ${p} does not divide 2x, so no shoot dies.`
          : p === 2 && v === 0
            ? "From modulo 8 on there are four roots at each step. Two of them go on, and two are crossed out. The digit that is right becomes visible one step late."
            : `Here ${p} divides x, so ${p} divides the slope 2x. The equation sees each digit late, and many shoots die.`}
      </p>
    </>
  );
}

/** The equation x² = c with a prime of the reader's own: all roots modulo the powers of p (`tree`, and `shoots` for the prime 2 first), and what a start is worth (`start`). */
export default function SquareRoots({ show = "tree" }: { show?: "tree" | "shoots" | "start" }) {
  const store = show === "tree" ? own : two;
  const { p, c, a } = store.use();
  const given = GIVEN[show];
  const pick = <Choose names={given.map((e) => e.name)} at={given.findIndex((e) => e.p === p && e.c === c && (!("a" in e) || e.a === a))} on={(i) => store.set(given[i])} label="An equation to begin with" />;
  const equation = (
    <>
      <i>x</i>² = <Scrub value={c} min={-40} max={40} px={10} label="The square" on={(v) => store.set({ c: v })} /> and the prime <Scrub value={PRIMES.indexOf(p)} min={0} max={4} px={26} label="The prime" show={(i) => PRIMES[i]} on={(i) => store.set({ p: PRIMES[i] })} />
    </>
  );
  if (show === "start") {
    const s = start(a, c, p);
    const exact = s.m === Infinity;
    return (
      <>
        <p>
          Take {equation}. You begin with <i>a</i> = <Scrub value={a} min={-40} max={40} px={10} label="The start" on={(v) => store.set({ a: v })} />.
        </p>
        {pick}
        <div className="duo">
          <div className="nt-keep" style={{ "--keep": "6em" } as React.CSSProperties}>
            <p>
              The value: {a < 0 ? `(${signed(a)})` : a}² {c < 0 ? "+" : "−"} {Math.abs(c)} = {signed(a * a - c)}. {exact ? "It is 0." : `${p} divides it ${often(s.m)}.`}
            </p>
            <p>
              The slope: 2 · {a < 0 ? `(${signed(a)})` : a} = {signed(2 * a)}. {a ? `${p} divides it ${often(s.s)}.` : "It is 0."}
            </p>
          </div>
          <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as React.CSSProperties}>
            {exact ? (
              <>
                <p className="big">{signed(a)} is itself a root.</p>
                <p>There is nothing to improve.</p>
              </>
            ) : s.good ? (
              <>
                <p className="big">
                  {s.m} is more than 2 · {s.s}. There is a root near {signed(a)}.
                </p>
                <p>
                  The difference between the root and {signed(a)} is divisible by {p} exactly {often(s.right)}, for {s.m} − {s.s} = {s.right}. So the last {s.right === 1 ? "digit" : `${s.right} digits`} of {signed(a)} {s.right === 1 ? "is" : "are"} right, and the next one is wrong.
                </p>
              </>
            ) : (
              <>
                <p className="big">{a ? `${s.m} is not more than 2 · ${s.s}. The theorem says nothing.` : "The slope is 0. The theorem says nothing."}</p>
                <p>{square(c, p) ? `There ${c ? "are roots" : "is a root"}, but this start does not prove it.` : `And in fact ${signed(c)} is no square of a ${p}-adic integer.`}</p>
              </>
            )}
          </div>
        </div>
      </>
    );
  }
  return (
    <>
      <p>
        {show === "tree" ? "Take" : "Now with an equation of your own:"} {equation}. The rows are the roots modulo {p}, {p * p}, {p ** 3} and so on, from below. {show === "tree" ? "Each row knows one digit more." : "Crosses are roots that do not go on."}
      </p>
      {pick}
      <div className="duo">
        <Tree p={p} c={c} />
        <div className="duo__say" aria-live="polite" style={{ "--say": "10em" } as React.CSSProperties}>
          <Verdict p={p} c={c} />
        </div>
      </div>
    </>
  );
}
