"use client";

import { Choose, Scrub, kept } from "../kit";
import { gcd, mod, upTo } from "./groups";
import { divisors, lcm, shares } from "./integers";
import { Arrow, Dial, hour, raised } from "./parts";
import { Places } from "./rows";
import { count, short, sup } from "./said";

/** Two elements a and b of the residues modulo n. */
const own = kept({ n: 12, a: 1, b: 2 });
const GIVEN = [
  { n: 12, a: 1, b: 2 },
  { n: 12, a: 3, b: 9 },
  { n: 12, a: 4, b: 6 },
  { n: 12, a: 3, b: 4 },
];
const place = (n: number, k: number) => n / gcd(n, k);

function Sum({ bounds }: { bounds: boolean }) {
  const { n, a, b } = own.use();
  const s = mod(a + b, n);
  const [p, q, r] = [place(n, a), place(n, b), place(n, s)];
  const [L, d] = [lcm(p, q), gcd(p, q)];
  const walk = upTo(r).map((i) => mod(i * s, n));
  const left = divisors(L).filter((x) => x % (L / d) === 0);
  return (
    <>
      <p>
        {bounds ? "Your two residues" : "Two residues"} modulo <Scrub value={n} min={1} max={24} label="The modulus" on={(v) => own.set({ n: v, a: Math.min(a, v - 1), b: Math.min(b, v - 1) })} />: <i>a</i> = <Scrub value={a} min={0} max={n - 1} label="The residue a" on={(v) => own.set({ a: v })} /> and <i>b</i> = <Scrub value={b} min={0} max={n - 1} label="The residue b" on={(v) => own.set({ b: v })} />. The arrows are the steps of <i>a</i> + <i>b</i>.
      </p>
      <Choose names={GIVEN.map((g) => `${g.a} + ${g.b} modulo ${g.n}`)} at={GIVEN.findIndex((g) => g.n === n && g.a === a && g.b === b)} on={(i) => own.set(GIVEN[i])} label="Two residues to begin with" />
      <div className="duo">
        <Dial names={upTo(n).map(String)} look={(i) => (walk.includes(i) ? "on" : undefined)} label={`The multiples of ${s} modulo ${n}: ${walk.join(", ")}`}>
          {walk.map((x) => (
            <Arrow key={x} from={hour(x, n)} to={hour(mod(x + s, n), n)} head={r !== 2} look="on" />
          ))}
        </Dial>
        <div className="duo__say" aria-live="polite" style={{ "--say": "14em" } as React.CSSProperties}>
          <p>
            {a} has order {p}, and {b} has order {q}.
          </p>
          <p className="big">
            Their sum {s} has order {r}.
          </p>
          {bounds ? (
            <>
              <p>
                It must divide {L} and be a multiple of {L}/{d} = {L / d}. {left.length === 1 ? `So only ${L} is left: the two orders decide.` : `So it is one of ${short(left)}.`}
              </p>
              <p>{left.length > 1 && (r === L ? "Here the upper bound is reached." : r === L / d ? "Here the lower bound is reached." : "Here it lies strictly between the bounds.")}</p>
            </>
          ) : (
            <p>{r === p * q ? (p === 1 || q === 1 ? "One of the two is 0 and changes nothing." : `This is the product ${p} · ${q}.`) : r === L ? `This is the least common multiple of ${p} and ${q}, not their product.` : `This is not even the least common multiple of ${p} and ${q}, which is ${L}.`}</p>
          )}
        </div>
      </div>
    </>
  );
}

const table = kept({ m: 4, n: 2 });
/** The powers of ab on the table of all aⁱbʲ, if only e is a power of both. */
function Table() {
  const { m, n } = table.use();
  const L = lcm(m, n);
  const at = (i: number, j: number) => upTo(L).find((k) => k % n === i && k % m === j);
  const power = (x: string, k: number) => (k === 0 ? "e" : k === 1 ? x : x + sup(k));
  return (
    <>
      <p>
        Let <i>a</i> have order <Scrub value={m} min={1} max={8} label="The order of a" on={(v) => table.set({ m: v })} /> and <i>b</i> order <Scrub value={n} min={1} max={8} label="The order of b" on={(v) => table.set({ n: v })} />, let them commute, and let only <i>e</i> be a power of both. Each step with <i>ab</i> goes one column on and one row down.
      </p>
      <div className="duo">
        <Places cols={upTo(m).map((j) => power("a", j))} rows={upTo(n).map((i) => power("b", i))} corner="" look={(i, j) => (at(i, j) === undefined ? "none" : at(i, j) ? "on" : "soft")} label="The products of a power of a and a power of b, with the number of the step that leads there">
          {(i, j) => `${at(i, j) ?? ""}`}
        </Places>
        <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as React.CSSProperties}>
          <p className="big">After {count(L, "step")} one is back at the corner.</p>
          <p>
            {L === m * n
              ? `The walk goes through ${m * n > 1 ? `all ${m * n} places` : "the only place"}. So ab has order ${m} · ${n}${m * n > 1 ? ", and a and b themselves are among its powers" : ""}.`
              : `The walk goes through ${L} of the ${m * n} places. It never meets a or b, so these are no powers of ab.`}
          </p>
          <p>{L === m * n ? `${m} and ${n} have no common divisor except 1.` : `Both orders are divisible by ${gcd(m, n)}.`}</p>
        </div>
      </div>
    </>
  );
}

const lengths = kept({ m: 60, n: 90 });
/** Each prime from the side where it has the larger exponent. */
function Reach() {
  const { m, n } = lengths.use();
  const s = shares(m, n);
  const L = lcm(m, n);
  const pow = (x: string, k: number, of: number) => (k === of ? "" : k === 1 ? x : x + sup(k));
  const [x, y] = [pow("a", m / s.m, m), pow("b", n / s.n, n)];
  const show = (p: number, k: number) => (k ? p + (k > 1 ? sup(k) : "") : "nothing");
  return (
    <>
      <p>
        Let <i>a</i> have order <Scrub value={m} min={1} max={90} label="The order of a" on={(v) => lengths.set({ m: v })} />, let <i>b</i> have order <Scrub value={n} min={1} max={90} label="The order of b" on={(v) => lengths.set({ n: v })} />, and let them commute.
      </p>
      <div className="duo duo--even">
        <ul className="holds holds--plain">
          {s.all.map((q) => (
            <li key={q.p}>
              <b>{q.p}</b>
              <span>
                In {m} there is {show(q.p, q.left)}, in {n} there is {show(q.p, q.right)}. Take {show(q.p, Math.max(q.left, q.right))} from {q.side ? `${n}, for b` : `${m}, for a`}.
              </span>
            </li>
          ))}
          {!s.all.length && (
            <li>
              <b />
              <span>There is no prime to share out.</span>
            </li>
          )}
        </ul>
        <div className="duo__say" aria-live="polite" style={{ "--say": "12em" } as React.CSSProperties}>
          <p className="big">
            {x || y ? raised(`${[x, y].filter(Boolean).join(" · ")} has order ${L}.`) : "Both are e, of order 1."}
          </p>
          <p>
            {x && y
              ? raised(`For ${x} has order ${s.m}, and ${y} has order ${s.n}. These have no common divisor except 1, and ${s.m} · ${s.n} = ${L}.`)
              : x || y
                ? `${m === n ? "The two orders are the same" : `${L} is already the order of ${x ? "a" : "b"}`}, so the other element is not needed.`
                : ""}
          </p>
          <p>{gcd(m, n) === 1 ? "Here ab itself would do." : `Of ab alone one knows only that its order divides ${L} and is a multiple of ${L / gcd(m, n)}.`}</p>
        </div>
      </div>
    </>
  );
}

/** Two commuting elements and their orders: a sum on the dial (`sum`), the same with the two bounds (`bounds`), the table of products (`table`), the least common multiple (`reach`). */
export default function TwoOrders({ show = "sum" }: { show?: "sum" | "bounds" | "table" | "reach" }) {
  return show === "table" ? <Table /> : show === "reach" ? <Reach /> : <Sum bounds={show === "bounds"} />;
}
