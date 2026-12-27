"use client";

import { Choose, Scrub, kept } from "../kit";
import { Line, Names, PRIMES, WIDTH, X } from "./line";
import { factors, over, roots } from "./numbers";

/** The reader's number n in place of 12, and d for the ring of a square root of d. */
const own = kept({ n: 20, d: 2 });
const and = (all: (number | string)[]) => (all.length < 2 ? `${all[0]}` : `${all.slice(0, -1).join(", ")} and ${all.at(-1)}`);

function Parts({ n, ps }: { n: number; ps: number[] }) {
  if (n === 0)
    return (
      <>
        <p className="big">Make 0 zero, and nothing changes.</p>
        <p>All points are still there. But if 0 is made invertible, then 1 = 0. That ring has one element and no point at all.</p>
      </>
    );
  if (n === 1)
    return (
      <>
        <p className="big">Make 1 zero, and nothing is left.</p>
        <p>The ring has one element and no point. And to make 1 invertible changes nothing, so all points are in the other ring.</p>
      </>
    );
  return (
    <>
      <p className="big">
        {and(ps)} {ps.length > 1 ? "go" : "goes"} to ℤ/{n}. Everything else goes to ℤ[1/{n}].
      </p>
      <p>
        {n} is zero exactly at {ps.length > 1 ? "these points" : "this point"}, for {n === ps[0] ? "it is a prime number" : `${n} = ${factors(n).map(([p, e]) => Array(e).fill(p).join(" · ")).join(" · ")}`}. {factors(n).some(([, e]) => e > 1) ? "That a prime number occurs twice cannot be seen in the points. " : ""}The bar {"{0}"} goes to the second ring.
      </p>
    </>
  );
}

function Glue({ n, ps }: { n: number; ps: number[] }) {
  if (n < 2)
    return (
      <>
        <p className="big">Nothing is torn.</p>
        <p>One of the two rings has only one element and no point. So the pairs are a copy of ℤ, and the space is the same as before.</p>
      </>
    );
  return (
    <>
      <p className="big">
        {and(ps)} {ps.length > 1 ? "have" : "has"} been torn off.
      </p>
      <p>
        In ℤ {ps.length > 1 ? "these points touch" : "this point touches"} the bar. Among the pairs the element (1, 0) is zero at the bar and not zero at {and(ps)}. So {ps.length > 1 ? "they do" : "it does"} not touch the bar any more, though no point was lost.
      </p>
    </>
  );
}

/** The reader's number in three parts of the text: two rings (`parts`), their pairs (`glue`), and the points over each prime number of a ring with √d (`over`). */
export default function OwnModulus({ show = "parts" }: { show?: "parts" | "glue" | "over" }) {
  const { n, d } = own.use();
  const ps = n > 1 ? factors(n).map(([p]) => p) : [];
  const divides = (p: number) => n % p === 0;
  if (show === "over") return <Over d={d} />;
  const glue = show === "glue";
  const beyond = ps.filter((p) => p > PRIMES.at(-1)!);
  return (
    <>
      <p>
        {glue ? "Now the pairs, for your number " : "Take your own number "}
        <i>n</i> = <Scrub value={n} min={0} max={60} px={10} label="The number n" on={(v) => own.set({ n: v })} />
        {glue ? <>, with one entry from ℤ/{n} and one from ℤ[1/{n}].</> : " in place of 12."}
      </p>
      <div className="duo">
        <svg viewBox={`0 0 ${WIDTH} ${glue ? 250 : 330}`} className="art art--square" role="img" aria-label={ps.length ? `The prime divisors ${and(ps)} are apart from the others` : "All points are in one ring"}>
          {glue ? (
            <>
              <Line y={70} has={() => true} bar name="ℤ" />
              {PRIMES.map((p, i) => (
                <path key={p} className="rs-tie" d={n > 1 && divides(p) ? `M${X(i)} 84V142` : `M${X(i)} 84V182`} opacity={n > 1 && divides(p) ? 1 : 0.35} />
              ))}
              <path className="rs-bar" d={`M46 ${196}H${WIDTH - 24}`} />
              {PRIMES.map((p, i) => (n > 1 && divides(p) ? <circle key={p} cx={X(i)} cy={154} r={9} className="rs-other" /> : <circle key={p} cx={X(i)} cy={196} r={9} className="rs-on" />))}
              <Names y={236} />
            </>
          ) : (
            <>
              <Line y={60} has={() => true} bar name="ℤ" />
              <Line y={160} has={divides} bar={n === 0} name={`ℤ/${n}`} kind="rs-other" />
              <Line y={260} has={(p) => n > 0 && !divides(p)} bar={n > 0} name={`ℤ[1/${n}]`} />
              <Names y={308} />
            </>
          )}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as React.CSSProperties}>
          {glue ? <Glue n={n} ps={ps} /> : <Parts n={n} ps={ps} />}
          {beyond.length > 0 && <p>(The point {beyond[0]} lies to the right of the picture.)</p>}
        </div>
      </div>
    </>
  );
}

function Over({ d }: { d: number }) {
  const name = d < 0 ? `−${-d}` : `${d}`;
  const kinds = PRIMES.map((p) => over(d, p));
  const square = Number.isInteger(Math.sqrt(d));
  const list = (k: "double" | "two" | "field") => PRIMES.filter((_, i) => kinds[i] === k);
  const y = (i: number, side: number) => 110 + side * (kinds[i] === "two" ? 44 : 0);
  const [two, field, double] = [list("two"), list("field"), list("double")];
  const curve = (side: number) => `M${X(0) - 26} ${110 + side * (d === 0 ? 0 : 20)}L${PRIMES.map((_, i) => `${X(i)} ${y(i, side)}`).join("L")}L${WIDTH - 22} ${110 + side * (d === 0 ? 0 : 20)}`;
  return (
    <>
      <p>
        Take a number √<i>d</i> in place of i, that is, make <span style={{ whiteSpace: "nowrap" }}><i>X</i>² − <i>d</i></span> zero among the polynomials with whole coefficients. Your <i>d</i> is <Scrub value={d} min={-12} max={12} label="The number d" on={(v) => own.set({ d: v })} />.
      </p>
      <Choose names={["d = −1", "d = 2", "d = −5", "d = 4", "d = 0"]} at={[-1, 2, -5, 4, 0].indexOf(d)} on={(i) => own.set({ d: [-1, 2, -5, 4, 0][i] })} label="A number d" />
      <div className="duo">
        <svg viewBox={`0 0 ${WIDTH} 270`} className="art art--square" role="img" aria-label={PRIMES.map((p, i) => `over ${p} ${kinds[i] === "two" ? "two points" : "one point"}`).join(", ")}>
          {PRIMES.map((p, i) => (
            <path key={p} className="rs-tie" d={`M${X(i)} 40V212`} opacity={0.35} />
          ))}
          <path className="rs-curve" d={curve(1)} />
          <path className="rs-curve" d={curve(-1)} />
          {PRIMES.map((p, i) => (kinds[i] === "two" ? [1, -1].map((s) => <circle key={`${p}${s}`} cx={X(i)} cy={y(i, s)} r={8} className="rs-on" />) : <circle key={p} cx={X(i)} cy={110} r={kinds[i] === "field" ? 10 : 8} className={kinds[i] === "field" ? "rs-field" : "rs-on"} />))}
          <path className="rs-bar" d={`M46 212H${WIDTH - 24}`} />
          {PRIMES.map((p, i) => (
            <circle key={p} cx={X(i)} cy={212} r={7} className="rs-on" />
          ))}
          <Names y={250} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "14em" } as React.CSSProperties}>
          <p className="big">{d === 0 ? "One point over each prime number." : `Two points over ${two.length ? and(two) : "none of these prime numbers"}.`}</p>
          {d === 0 ? (
            <p>Here X² = 0, so X is zero at every point, and the points are those of ℤ.</p>
          ) : (
            <>
              <p>{two.length > 0 && `There ${name} is a square and not 0: ${roots([-d, 0, 1], two[0]).join(" and ")} have the square ${name} modulo ${two[0]}.`}</p>
              <p>
                {field.length > 0 && `Over ${and(field)} (hollow) ${name} is no square. There is one point, and its field has p² elements. `}
                Over {and(double)} the two values of the root are equal, and there is one point.
              </p>
              {square && <p>Your {d} is a square, so there are two copies of the line. They meet over {and(double)}.</p>}
            </>
          )}
        </div>
      </div>
    </>
  );
}
