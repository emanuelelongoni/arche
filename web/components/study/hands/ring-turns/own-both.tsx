"use client";

import { kept } from "../kit";
import { Choose, Say, Up, and, count } from "../ring-shared/parts";
import { closes, direction, relation, type G } from "./directions";
import { Pulled, product, said } from "./number";

const own = kept<{ z: G; w: G }>({ z: [2, 1], w: [3, 1] });
const GIVEN: { name: string; z: G; w: G }[] = [
  { name: "2 + i and 3 + i", z: [2, 1], w: [3, 1] },
  { name: "2 + i and 3 + 2i", z: [2, 1], w: [3, 2] },
  { name: "8 + i and 3 + 2i", z: [8, 1], w: [3, 2] },
  { name: "with a diagonal", z: [2, 1], w: [3, 3] },
];

/** Two angles of the reader's own: do some turns by the one and some by the other lead back together? */
export default function OwnBoth() {
  const { z, w } = own.use();
  const none = [z, w].some(([a, b]) => !a && !b);
  const [d, f] = none ? [null, null] : [direction(z), direction(w)];
  const r = d && f && relation(d, f);
  const alone = d && f && (closes(d) ? z : closes(f) ? w : null);
  const primes = d && f ? [...new Set([...d.n.keys(), ...f.n.keys()])] : [];
  const turns = (n: number, x: G) => `${count(Math.abs(n), "turn")} by the angle of ${said(x)}`;
  return (
    <Up>
      <p>
        Two numbers of your own: <Pulled z={z} name="first number" on={(to) => own.set({ z: to })} /> and <Pulled z={w} name="second number" on={(to) => own.set({ w: to })} />.
      </p>
      <Choose names={GIVEN.map((x) => x.name)} at={GIVEN.findIndex((x) => x.z.join() === z.join() && x.w.join() === w.join())} on={(i) => own.set({ z: GIVEN[i].z, w: GIVEN[i].w })} label="Two numbers to begin with" />
      <Say high="11em">
        {!d || !f ? (
          <p className="big">0 has no direction.</p>
        ) : (
          <>
            <p>
              Direction of {said(z)}: {product(d)}
              <br />
              Direction of {said(w)}: {product(f)}
            </p>
            <p className="big">
              {!r ? "No turns by the two lead back together." : alone ? `${said(alone)} closes alone, after ${count(closes(alone === z ? d : f)!, "turn")}.` : `${turns(r[0], z)} and ${turns(r[1], w)}${r[1] < 0 ? " the other way round" : ""} lead back.`}
            </p>
            <p>
              {!r
                ? `The exponents that belong to ${and(primes)} would all have to become 0. ${primes.length > 1 ? "For these two numbers that needs 0 turns by each." : ""}`
                : alone
                  ? "It has no exponent that belongs to a prime number."
                  : `Then the exponent${primes.length > 1 ? "s" : ""} that belong${primes.length > 1 ? "" : "s"} to ${and(primes)} ${primes.length > 1 ? "are" : "is"} 0, and that of 1 + i is divisible by 8. Fewer turns do not do it.`}
            </p>
          </>
        )}
      </Say>
    </Up>
  );
}
