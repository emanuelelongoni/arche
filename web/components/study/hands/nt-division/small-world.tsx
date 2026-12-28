"use client";

import { Choose, Scrub, kept } from "../kit";
import { and, count } from "./parts";
import { splittings, upTo, whole } from "./whole";
import "./division.css";

const own = kept({ n: 45, m: 3 });
const GIVEN = [45, 225, 441, 693];
/** The least number with two splittings in the world of the remainder 1 modulo m. In the first two worlds there is none. */
export const LEAST: Record<number, number | null> = { 1: null, 2: null, 3: 100, 4: 441, 5: 336, 6: 3025, 7: 792, 8: 1089 };
const product = (s: number[]) => s.join(" · ");
const ordinary = (n: number) => product(splittings(n, 1)[0]);

function Ways({ n, m }: { n: number; m: number }) {
  const all = splittings(n, m);
  return (
    <>
      {all.map((s, i) => (
        <div key={i} style={{ fontSize: "1.25em", fontFeatureSettings: '"lnum"' }}>
          {n} = {product(s)}
        </div>
      ))}
    </>
  );
}

/** The world of the numbers 1, 5, 9, 13, …, with a number of the reader's own (`one`), and other worlds of this kind (`many`). */
export default function SmallWorld({ show = "one" }: { show?: "one" | "many" }) {
  const { n, m } = own.use();
  if (show === "many") {
    const first = LEAST[m];
    const world = upTo(5).map((i) => 1 + i * m);
    return (
      <>
        <p>
          Here is a world for each number. Take all positive integers of the form 1 + <Scrub value={m} min={1} max={8} px={26} label="The distance of neighbours in the world" on={(v) => own.set({ m: v })} /> · <i>k</i>, that is, {world.join(", ")}, …
        </p>
        <div className="duo">
          <div className="nt-keep" style={{ "--keep": "8em" } as React.CSSProperties}>
            {first ? (
              <>
                <p>The least number that comes apart in two ways:</p>
                <Ways n={first} m={m} />
              </>
            ) : (
              <p>No number comes apart in two ways.</p>
            )}
          </div>
          <div className="duo__say" aria-live="polite" style={{ "--say": "12.5em" } as React.CSSProperties}>
            <p className="big">{first ? "Factorisation is not unique here." : m === 1 ? "This is our own world." : "It is unique here."}</p>
            <p>
              {first
                ? `In our world ${first} = ${ordinary(first)}. The two ways join these primes differently, and none of the primes that they join is a member.`
                : m === 1
                  ? "Both proofs go through."
                  : "The parts of an odd number are odd. So nobody misses anything, and each number comes apart as in our world. Both proofs stop, and the theorem holds."}
            </p>
            {first && <p>Two members differ by a multiple of {m}, and that is not a member. So the proof by subtracting stops here too.</p>}
          </div>
        </div>
      </>
    );
  }
  const all = splittings(n, 4);
  const single = whole(n, 4);
  return (
    <>
      <p>
        Choose a member of the small world: <Scrub value={n} min={5} max={1089} step={4} px={5} label="A number of the small world" show={(v) => v} on={(v) => own.set({ n: 1 + 4 * Math.round((v - 1) / 4) })} />
      </p>
      <Choose names={GIVEN} at={GIVEN.indexOf(n)} on={(i) => own.set({ n: GIVEN[i] })} label="A number to begin with" />
      <div className="duo">
        <div className="nt-keep" style={{ "--keep": "6.5em" } as React.CSSProperties}>
          <Ways n={n} m={4} />
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as React.CSSProperties}>
          <p className="big">{single ? `${n} cannot be split here.` : all.length === 1 ? "Only one way." : `${count(all.length, "way")}, and no part can be split further.`}</p>
          <p>
            {single && whole(n, 1)
              ? `It cannot be split in our world either, for ${n} is a prime number.`
              : single
                ? `In our world ${n} = ${ordinary(n)}, but the small world has none of these factors.`
                : (
                    <>
                      In our world {n} = {ordinary(n)}. {all.length > 1 ? <>The small world does not have {and([...new Set(splittings(n, 1)[0].filter((p) => p % 4 === 3))])}. It must join them in pairs, and that can be done in more than one way.</> : splittings(n, 1)[0].every((p) => p % 4 === 1) ? "All these primes are members of the small world." : "Those that the small world does not have can be joined in pairs in only one way."}
                    </>
                  )}
          </p>
        </div>
      </div>
    </>
  );
}
