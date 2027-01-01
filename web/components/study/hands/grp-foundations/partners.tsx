"use client";

import { Choose, Scrub, kept } from "../kit";
import { D4, Q8, S3, gcd, inverse, residues, size, units, upTo } from "./groups";
import { Arrow, Dial, hour } from "./parts";
import { and, count, short } from "./said";

/** The reader's group: `kind` is adding modulo n, multiplying the units modulo n, or one of three groups that are not abelian. */
const own = kept({ kind: 0, n: 8, m: 7 });
const KINDS = ["adding modulo n", "multiplying modulo n", "permutations of 1, 2, 3", "symmetries of a square", "quaternions"];

/** Each element beside its inverse: how many stay alone (`count`), what all of them give together (`product`), and the same for 1 · 2 · … · (n − 1) (`factorial`). */
export default function Partners({ show = "count" }: { show?: "count" | "product" | "factorial" }) {
  const { kind, n, m } = own.use();
  if (show === "factorial") return <Factorial n={m} />;
  const abelian = kind < 2;
  const at = show === "product" && !abelian ? 0 : kind;
  const g = [residues(n), units(n), S3, D4, Q8][at];
  const all = upTo(size(g));
  const alone = all.filter((x) => inverse(g, x) === x);
  const kinds = show === "product" ? KINDS.slice(0, 2) : KINDS;
  const product = all.reduce((p, x) => g.times(p, x), 0);
  const name = (x: number) => g.names[x];
  const rest = (all.length - alone.length) / 2;
  return (
    <>
      <Choose names={kinds} at={at} on={(i) => own.set({ kind: i })} label="Which group" />
      <p>
        {at < 2 ? (
          <>
            {show === "count" ? "The modulus is" : "Your modulus is"} <Scrub value={n} min={1} max={24} label="The modulus n" on={(v) => own.set({ n: v })} />. {at ? "Only the residues that have an inverse are here, and each is joined to it." : "Each residue is joined to its negative."}
          </>
        ) : (
          "Each element is joined to its inverse."
        )}{" "}
        Dark are those that stay alone.
      </p>
      <div className="duo">
        <Dial names={g.names} look={(i) => (alone.includes(i) ? "on" : undefined)} label={`Alone: ${alone.map(name).join(", ")}`}>
          {all.filter((x) => inverse(g, x) > x).map((x) => (
            <Arrow key={x} from={hour(x, all.length)} to={hour(inverse(g, x), all.length)} head={false} />
          ))}
        </Dial>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          {show === "count" ? (
            <>
              <p className="big">
                {all.length} = 2 · {rest} + {alone.length}
              </p>
              <p>
                {count(rest, "pair")}, and {alone.length === 1 ? `only ${name(alone[0])} stays` : `${and(alone.map(name))} stay`} alone.
              </p>
              <p>
                {all.length % 2 ? "The order is odd, and so is the number of those that stay alone. " : "The order is even, and so is the number of those that stay alone. "}
                {alone.length === 1 ? "There is no element of order 2." : `Without ${name(0)} there ${alone.length === 2 ? "remains one element" : `remain ${alone.length - 1} elements`} of order 2${alone.length > 2 ? ", an odd number" : ""}.`}
              </p>
            </>
          ) : (
            <>
              <p className="lab">all elements {at ? "multiplied" : "added"}</p>
              <p className="big">{at ? `The product of all is ${name(product)}.` : `The sum of all is ${name(product)}.`}</p>
              <p>
                {rest ? `The ${count(rest, "pair")} ${rest === 1 ? "gives" : "give"} nothing. ` : "There is no pair. "}
                {alone.length === 1
                  ? `Only ${name(0)} is left.`
                  : alone.length === 2
                    ? `${name(0)} and ${name(alone[1])} are left, and ${name(alone[1])} is the only element of order 2.`
                    : `${and(alone.map(name))} are left. Put x together with ${name(alone[1])} · x: that makes ${alone.length / 2} pairs, and each gives ${name(alone[1])}. With ${name(alone[2])} in its place each pair gives ${name(alone[2])}. Only ${name(0)} can be both.`}
              </p>
            </>
          )}
        </div>
      </div>
    </>
  );
}

function Factorial({ n }: { n: number }) {
  const from = upTo(n - 1).map((i) => i + 1);
  const partner = (x: number) => from.find((y) => (x * y) % n === 1);
  const without = from.filter((x) => !partner(x));
  const alone = from.filter((x) => partner(x) === x);
  const value = from.reduce((p, x) => (p * x) % n, 1);
  const d = from.find((x) => x > 1 && n % x === 0);
  return (
    <>
      <p>
        The numbers from 1 to {n - 1}, modulo <Scrub value={n} min={2} max={24} label="The number to be tested" on={(m) => own.set({ m })} />. Each that has an inverse is joined to it. Dark are those that are their own inverses, and dashed are those that have none.
      </p>
      <div className="duo">
        <Dial names={from.map(String)} look={(i) => (alone.includes(i + 1) ? "on" : without.includes(i + 1) ? "none" : undefined)} label={`Without an inverse: ${without.join(", ") || "none"}`}>
          {from.filter((x) => (partner(x) ?? 0) > x).map((x) => (
            <Arrow key={x} from={hour(x - 1, n - 1)} to={hour(partner(x)! - 1, n - 1)} head={false} />
          ))}
        </Dial>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">
            {n - 1}! = {value}
            {value === n - 1 && value !== 1 ? ` = −1` : ""} modulo {n}.
          </p>
          <p>
            {n === 2
              ? "Modulo 2 the numbers 1 and −1 are the same, so this is −1 too."
              : d === undefined
                ? `${n} is a prime, and so every number has an inverse. ${n > 3 ? "The pairs give 1, and " : "There is no pair, and "}${alone.join(" and ")} are left. So the product is −1.`
                : `Without an inverse: ${short(without)}. The divisor ${d} of ${n} is one of the factors. So ${n - 1}! is a multiple of ${d}, and ${n - 1}! + 1 is not. So it is no multiple of ${n} either.`}
          </p>
          {d !== undefined && gcd(value, n) === n && <p>Here the factors even give a multiple of {n} together.</p>}
        </div>
      </div>
    </>
  );
}
