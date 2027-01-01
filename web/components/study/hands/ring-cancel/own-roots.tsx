"use client";

import { Choose, Scrub, kept } from "../kit";
import { Chips, Say, count } from "../ring-shared/parts";
import { gcd, hours, mod, primePowers, rootsOfOne } from "./residues";

/** The reader's own clock, and one of its hours. */
const own = kept({ n: 21, x: 8 });
const GIVEN = [21, 24, 27, 29];

function Split({ n, x }: { n: number; x: number }) {
  const square = (x * x) % n;
  const plain = x === 1 % n || x === n - 1;
  const d = gcd(x - 1, n);
  return (
    <p>
      {square !== 1 % n
        ? "Touch one of the green hours."
        : plain
          ? `This is ${x === 1 % n ? "1" : "−1"}, as at school. It says nothing about ${n}.`
          : `So ${n} divides ${x - 1} · ${x + 1} and neither of the two. The greatest common divisor of ${x - 1} and ${n} is ${d}, and ${n} = ${d} · ${n / d}.`}
    </p>
  );
}

function Signs({ n, x }: { n: number; x: number }) {
  const parts = primePowers(n);
  /** The hour with the remainder r for q and the old ones for the others. */
  const put = (q: number, r: number) => own.set({ x: hours(n).find((y) => parts.every((o) => y % o.q === (o.q === q ? r : x % o.q)))! });
  const name = (r: number, q: number) => (r === 1 % q ? "1" : r === q - 1 ? "−1" : String(r));
  const ways = parts.map(({ q }) => rootsOfOne(q).length);
  const e = n % 2 ? ((x + 1) * ((n + 1) / 2)) % n : null;
  return (
    <>
      <div className="ringline">
        {parts.map(({ q }) => {
          const all = rootsOfOne(q).sort((a, b) => Number(a === q - 1) - Number(b === q - 1) || a - b);
          const order = q > 2 ? [1, ...all.filter((r) => r > 1 && r < q - 1), q - 1] : all;
          return (
            <span key={q}>
              on {q} hours <Choose names={order.map((r) => name(r, q))} at={order.indexOf(x % q)} on={(i) => put(q, order[i])} label={`A square root of one on ${q} hours`} />
            </span>
          );
        })}
      </div>
      <p className="big">{n === 1 ? "0² = 0 leaves 0, the only hour. Here 0 and 1 are the same." : (x * x) % n === 1 % n ? `Together this is the hour ${x}, and ${x}² = ${x * x} leaves 1.` : `The hour ${x} has another square. Choose above.`}</p>
      <p>
        {n === 1 ? "With one hour there is nothing to choose." : parts.length === 1 ? `${n} has only one prime factor. So there is only one choice to make: ${count(ways[0], "possibility", "possibilities")}.` : `${n} = ${parts.map((o) => o.q).join(" · ")}. The choices are free, so there are ${ways.join(" · ")} = ${ways.reduce((a, b) => a * b, 1)} hours with the square one.`}{" "}
        {e !== null && (x * x) % n === 1 % n && n > 1 && `The idempotent that belongs to ${x} is ${e}: it is 1 where you chose 1, and 0 where you chose −1.`}
        {e === null && "Here 2 has no inverse, so the formula ½(1 + x) for an idempotent cannot be written down."}
      </p>
    </>
  );
}

/** One clock in two parts of the text: which hours have the square one, and what an extra one tells about n (`split`); and how they are put together from signs (`signs`). */
export default function OwnRoots({ show = "split" }: { show?: "split" | "signs" }) {
  const { n, x } = own.use();
  const roots = rootsOfOne(n);
  const clock = (to: number) => {
    const r = rootsOfOne(to);
    own.set({ n: to, x: r.find((y) => y > 1 && y < to - 1) ?? r[0] });
  };
  return (
    <>
      <p>
        {show === "split" ? "A clock" : "Your clock"} with <Scrub value={n} min={1} max={60} px={9} label="Hours of the clock" on={clock} /> {n === 1 ? "hour" : "hours"}.{" "}
        {show === "split" ? `${count(roots.length, "of its hours has", "of its hours have")} the square one.` : n > 1 && `Choose a square root of one for ${primePowers(n).map((o) => o.q).join(" and for ")}.`}
      </p>
      <Choose names={GIVEN.map((g) => `${g} hours`)} at={GIVEN.indexOf(n)} on={(i) => clock(GIVEN[i])} label="A clock to begin with" />
      {show === "split" && <Chips of={hours(n)} label="The hours. Choose one" at={x} on={(y) => own.set({ x: y })} shade={(y) => (roots.includes(y) ? "yes" : undefined)} />}
      <Say high={show === "split" ? "6.5em" : "11em"}>
        {show === "split" ? (
          <>
            <p className="big">
              {x}² = {x * x} leaves {mod(x * x, n)}.
            </p>
            <Split n={n} x={x} />
          </>
        ) : (
          <Signs n={n} x={x} />
        )}
      </Say>
    </>
  );
}
