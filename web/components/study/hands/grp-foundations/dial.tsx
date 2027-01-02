"use client";

import { Choose, Scrub, kept } from "../kit";
import { gcd, mod, upTo } from "./groups";
import { Arrow, Dial, hour } from "./parts";
import { and, count, short } from "./said";

/** The reader's own dial: n hours, steps of k hours, and an exponent m. */
const own = kept({ n: 12, k: 5, m: 8 });
const GIVEN = [
  { name: "12 hours, steps of 5", n: 12, k: 5 },
  { name: "12 hours, steps of 8", n: 12, k: 8 },
  { name: "7 hours, steps of 3", n: 7, k: 3 },
  { name: "20 hours, steps of 14", n: 20, k: 14 },
];

function Walk({ n, k }: { n: number; k: number }) {
  const seen = upTo(n / gcd(n, k)).map((i) => mod(i * k, n));
  return (
    <>
      <p className="big">{seen.length === 1 ? "You never leave the top." : `After ${seen.length} steps you are back.`}</p>
      <p>
        {short(seen, 13)}
        {seen.length > 1 ? ", and then 0 again." : ", again and again."}
      </p>
      <p>{seen.length === n ? (n === 1 ? "This dial has only one hour." : `You have been at every one of the ${n} hours.`) : `You have been at ${seen.length} of the ${n} hours.`}</p>
    </>
  );
}

function Why({ n, k }: { n: number; k: number }) {
  const d = gcd(n, k);
  const same = upTo(n).filter((j) => gcd(n, j) === d);
  const others = same.filter((j) => j !== mod(k, n));
  return (
    <>
      <p className="big">
        gcd({n}, {k}) = {d}, and {n}/{d} = {n / d}.
      </p>
      <p>
        So {n / d === 1 ? "one step brings you back" : `${n / d} steps bring you back for the first time`}: {n / d} · {k} = {(n / d) * k} is a multiple of {n}
        {n / d > 1 && ", and no smaller number of steps gives one"}.
      </p>
      <p>
        {others.length ? `Steps of ${and(others.length > 8 ? [...others.slice(0, 7), "more"] : others)} visit the same hours${d === n || d === mod(k, n) ? "" : d === 1 ? ", all of them" : `, the multiples of ${d}`}.` : n === 1 ? "There is nowhere else to go." : "No other step visits exactly these hours."}{" "}
        {n > 2 && others.includes(mod(-k, n)) && `Steps of ${mod(-k, n)} run the same way backwards.`}
      </p>
    </>
  );
}

function Roots({ n, m }: { n: number; m: number }) {
  const d = gcd(n, m);
  const all = upTo(d).map((i) => (i * n) / d);
  return (
    <>
      <p className="big">
        {count(d, "hour")} x {d === 1 ? "satisfies" : "satisfy"} {m}x = 0.
      </p>
      <p>
        {d === 1 ? "Only 0, " : `They are ${short(all)}, `}since gcd({n}, {m}) = {d}.
      </p>
      <p>{m === 0 ? "The equation 0x = 0 asks for nothing, and every hour satisfies it." : d === m ? `As ${m} divides ${n}, there are just as many as the number ${m} says.` : `The equation ${d === 1 ? "" : d}x = 0 has the same solutions.`}</p>
    </>
  );
}

/** Steps of k hours on a dial with n hours: the walk (`walk`), the reason for its length (`why`), and the hours x with mx = 0 (`roots`). */
export default function OwnDial({ show = "walk" }: { show?: "walk" | "why" | "roots" }) {
  const { n, k, m } = own.use();
  const roots = show === "roots";
  const steps = n / gcd(n, k);
  const seen = roots ? upTo(n).filter((x) => (x * m) % n === 0) : upTo(steps).map((i) => mod(i * k, n));
  const Say = { walk: Walk, why: Why, roots: Roots }[show];
  return (
    <>
      <p>
        {show === "walk" ? "A dial" : "Your dial"} with <Scrub value={n} min={1} max={24} label="Hours on the dial" on={(v) => own.set({ n: v })} /> {n === 1 ? "hour" : "hours"}
        {roots ? (
          <>
            , and the equation <Scrub value={m} min={0} max={30} label="The exponent m" on={(v) => own.set({ m: v })} />
            <i>x</i> = 0.
          </>
        ) : (
          <>
            , in steps of <Scrub value={k} min={0} max={30} label="Hours in one step" on={(v) => own.set({ k: v })} />.
          </>
        )}
      </p>
      {show === "walk" && <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.n === n && g.k === k)} on={(i) => own.set({ n: GIVEN[i].n, k: GIVEN[i].k })} label="A dial to begin with" />}
      <div className="duo">
        <Dial names={upTo(n).map(String)} look={(i) => (seen.includes(i) ? "on" : undefined)} label={`A dial with ${n} hours. Marked are ${seen.join(", ")}.`}>
          {!roots && seen.map((x) => <Arrow key={x} from={hour(x, n)} to={hour(mod(x + k, n), n)} head={steps !== 2} look="on" />)}
        </Dial>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <Say n={n} k={k} m={m} />
        </div>
      </div>
    </>
  );
}
