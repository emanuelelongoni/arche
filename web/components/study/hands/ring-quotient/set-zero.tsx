"use client";

import { useState, type ReactNode } from "react";
import { Choose, Scrub, kept } from "../kit";
import { and, combine, divides, euclid, gcd, lcm, upTo } from "./integers";
import "./cells.css";

/** The two numbers that the reader sets equal to zero. */
const own = kept({ a: 6, b: 10 });
const GIVEN = [
  { a: 6, b: 10 },
  { a: 8, b: 20 },
  { a: 9, b: 16 },
  { a: 5, b: 15 },
  { a: 0, b: 7 },
];
const LAST = 40;

const Two = ({ change }: { change?: () => void }) => {
  const { a, b } = own.use();
  const put = (c: Partial<{ a: number; b: number }>) => (own.set(c), change?.());
  return (
    <Choose
      names={GIVEN.map((g) => `${g.a} and ${g.b}`)}
      at={GIVEN.findIndex((g) => g.a === a && g.b === b)}
      on={(i) => put(GIVEN[i])}
      label="Two numbers to begin with"
    />
  );
};

/** Press two numbers that are zero, and their difference becomes zero. It stops at the multiples of the greatest common divisor. */
function Drag() {
  const { a, b } = own.use();
  const [more, setMore] = useState<number[]>([]);
  const [first, setFirst] = useState<number | null>(null);
  const [say, setSay] = useState<string | null>(null);
  const [g, u, v] = euclid(a, b);
  const zero = [0, a, b, ...more];
  const done = zero.includes(g);
  const fresh = () => (setMore([]), setFirst(null), setSay(null));
  const isZero = (k: number) => (done ? divides(g, k) : zero.includes(k));
  const press = (k: number) => {
    if (done) return;
    if (!isZero(k)) return (setFirst(null), setSay(`Nothing says yet that ${k} is zero. Press two dark numbers.`));
    if (first === null) return (setFirst(k), setSay(`${k} is zero. And which other one?`));
    const [hi, lo] = [Math.max(first, k), Math.min(first, k)];
    const d = hi - lo;
    setFirst(null);
    setSay(zero.includes(d) ? `${hi} − ${lo} = ${d}. That we knew already.` : `${hi} − ${lo} = ${d}. So ${d} is zero too.`);
    if (!zero.includes(d)) setMore([...more, d]);
  };
  const left = g === 1 ? "Only one number is left, for every number is now the same as 0." : g ? `So ${g} numbers are left: ${g < 5 ? and(upTo(g)) : `0, 1, … , ${g - 1}`}. In the integers modulo ${g} they are different, so nothing more has to become zero.` : "";
  return (
    <>
      <p>
        I set <Scrub value={a} min={0} max={LAST} label="The first number that is set to zero" on={(n) => (own.set({ a: n }), fresh())} /> and{" "}
        <Scrub value={b} min={0} max={LAST} label="The second number that is set to zero" on={(n) => (own.set({ b: n }), fresh())} /> equal to zero.
        Press two dark numbers, and their difference becomes zero as well.
      </p>
      <Two change={fresh} />
      <div className="places" style={{ "--n": 14, "--few": 7 } as React.CSSProperties}>
        {upTo(LAST + 2).map((k) => (
          <button key={k} type="button" aria-label={`${k}${isZero(k) ? ", zero" : ""}`} data-on={isZero(k) ? "full" : undefined} data-now={first === k || undefined} onClick={() => press(k)}>
            {k}
          </button>
        ))}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7.5em" } as React.CSSProperties}>
        {done ? (
          <>
            <p className="big">{g ? (g === 1 ? "1 is zero, and so everything is." : `${g} is zero, and with it every multiple of ${g}.`) : "You asked for nothing. Only 0 is zero."}</p>
            {g > 0 && (
              <p>
                {g === a || g === b ? "" : `${combine(u, a, v, b).replace(/^/, `${g} = `)}. `}
                {left}
              </p>
            )}
          </>
        ) : (
          <p className="big">{say ?? `${a} and ${b} are zero, and 0 was zero before.`}</p>
        )}
      </div>
      <p className="hands__acts">
        {!done && (
          <button type="button" className="drill__link" onClick={() => setMore([...more, g])}>
            Show all that must become zero
          </button>
        )}
        {more.length > 0 && (
          <button type="button" className="drill__link" onClick={fresh}>
            Begin again
          </button>
        )}
      </p>
    </>
  );
}

const SETS = ["in both", "in one or the other", "sums"];
/** The two ideals of the reader beside each other: what lies in both, in one or the other, and the sums. */
function Both() {
  const { a, b } = own.use();
  const [at, set] = useState(1);
  const [g, l] = [gcd(a, b), lcm(a, b)];
  const inside = (k: number) => (at === 0 ? divides(l, k) : at === 1 ? divides(a, k) || divides(b, k) : divides(g, k));
  const nested = divides(a, b) || divides(b, a);
  const [hi, lo] = [Math.max(a, b), Math.min(a, b)];
  let say: [ReactNode, ReactNode];
  if (at === 0)
    say = [
      l ? `An ideal: the multiples of ${l}.` : "An ideal: only 0.",
      l > LAST + 1 ? `The first one after 0 is ${l}, far to the right of this picture.` : l ? `${l} is the least common multiple of ${a} and ${b}.` : "Every multiple of 0 is 0.",
    ];
  else if (at === 1)
    say = nested
      ? ["An ideal this time.", a === b ? "The two ideals are the same." : `Every multiple of ${divides(lo, hi) ? hi : lo} is a multiple of ${divides(lo, hi) ? lo : hi}. So one of the two contains the other, and nothing new comes in.`]
      : ["No ideal.", `${a} and ${b} lie in it. Their difference ${hi - lo} is a multiple of neither.`];
  else say = [g ? (g === 1 ? "An ideal: all integers." : `An ideal: the multiples of ${g}.`) : "An ideal: only 0.", g ? `${g} is the greatest common divisor, and a sum: ${combine(euclid(a, b)[1], a, euclid(a, b)[2], b)}.` : "0 + 0 is all there is."];
  return (
    <>
      <p>
        <i>I</i> consists of the multiples of <Scrub value={a} min={0} max={LAST} label="The first number" on={(n) => own.set({ a: n })} />, and <i>J</i> of those of{" "}
        <Scrub value={b} min={0} max={LAST} label="The second number" on={(n) => own.set({ b: n })} />. These are still your two numbers.
      </p>
      <Choose names={SETS} at={at} on={set} label="Which set" />
      <div className="places" style={{ "--n": 14, "--few": 7 } as React.CSSProperties}>
        {upTo(LAST + 2).map((k) => (
          <span key={k} data-on={inside(k) ? "full" : undefined}>
            {k}
          </span>
        ))}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6em" } as React.CSSProperties}>
        <p className="big">{say[0]}</p>
        <p>{say[1]}</p>
      </div>
    </>
  );
}

/** Two integers of the reader are set to zero: what follows (`forced`), and the two ideals compared (`both`). */
export default function SetZero({ show = "forced" }: { show?: "forced" | "both" }) {
  return show === "both" ? <Both /> : <Drag />;
}
