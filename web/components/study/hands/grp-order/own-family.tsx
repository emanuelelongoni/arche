"use client";

import { kept } from "../kit";
import { upTo } from "../grp-foundations/groups";
import { Disc } from "../grp-foundations/parts";
import { and, count } from "../grp-foundations/said";
import { FULL, closure, completed, rules } from "./sets";

/** Which subsets of a set with three elements the reader calls closed. */
const own = kept({ closed: [0, 1, 3, 4, 6, 7] });
const PLACE: [number, number][] = [[150, 290], [50, 200], [150, 200], [50, 110], [250, 200], [150, 110], [250, 110], [150, 20]];

/** A family of closed sets of the reader's own: is there a smallest one around every set (`family`)? What does closing do to a union (`union`)? Which rules, or keys, make it (`keys`)? */
export default function OwnFamily({ show = "family" }: { show?: "family" | "union" | "keys" }) {
  const mine = own.use().closed;
  // Further down only families count for which closing is possible. What is missing is put in, and named.
  const closed = show === "family" ? mine : completed(mine);
  const added = closed.filter((x) => !mine.includes(x));
  const letters = show === "keys" ? ["p", "q", "r"] : ["1", "2", "3"];
  const elements = (a: number) => letters.filter((_, i) => a & (1 << i));
  const set = (a: number) => (a ? `{${elements(a).join(", ")}}` : "∅");
  const bad = upTo(8).find((a) => closure(closed, a) === undefined);
  const around = bad === undefined ? [] : closed.filter((c) => (c & bad) === bad);
  const least = around.filter((c) => !around.some((d) => d !== c && (d & c) === d));
  const c = (a: number) => closure(closed, a)!;
  const grow = bad === undefined ? upTo(8).filter((a) => c(a) !== a) : [];
  const more = bad === undefined ? upTo(8).flatMap((a) => upTo(8).filter((b) => b > a && c(a | b) !== (c(a) | c(b))).map((b) => [a, b]))[0] : undefined;
  const keys = bad === undefined ? rules(closed) : [];
  return (
    <>
      <p>
        The eight subsets of {set(FULL)}. {show === "family" ? "Touch those that you want to call closed" : "Dark are those that you call closed. You can still change this"}.{added.length > 0 && ` ${and(added.map(set))} ${added.length === 1 ? "is" : "are"} added, for without ${added.length === 1 ? "it" : "them"} closing is not possible.`}
      </p>
      <div className="duo">
        <svg viewBox="0 -10 300 330" className="art art--square elements" role="group" aria-label="The subsets, larger ones higher">
          {upTo(8).flatMap((a) =>
            upTo(3)
              .filter((i) => !(a & (1 << i)))
              .map((i) => <path key={`${a},${i}`} className="stroke" data-look="none" style={{ strokeDasharray: "none" }} d={`M${PLACE[a].join(" ")}L${PLACE[a | (1 << i)].join(" ")}`} />),
          )}
          {upTo(8).map((a) => (
            <Disc key={a} x={PLACE[a][0]} y={PLACE[a][1]} name={a ? elements(a).join("") : "∅"} look={closed.includes(a) ? "on" : a === bad ? "soft" : undefined} now={a === bad} label={`${set(a)}, ${closed.includes(a) ? "closed" : "not closed"}`} pick={() => own.set({ closed: closed.includes(a) ? closed.filter((x) => x !== a) : [...closed, a].sort((x, y) => x - y) })} />
          ))}
        </svg>
        <div>
          <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as React.CSSProperties}>
            {bad !== undefined ? (
              <>
                <p className="big">Around {set(bad)} there is no smallest closed set.</p>
                <p>
                  {around.length === 0
                    ? `No closed set contains ${set(bad)}${bad === FULL ? ", since the whole set is not closed" : ""}.`
                    : `${and(least.map(set))} contain it, and ${least.length > 2 ? "none of them lies in all the others" : "neither lies in the other"}. Their intersection ${set(least.reduce((x, y) => x & y))} is not closed.`}
                </p>
              </>
            ) : show === "union" ? (
              <>
                <p className="big">{more ? `${set(more[0])} and ${set(more[1])} make more together.` : "Closing a union gives nothing new."}</p>
                <p>
                  {more
                    ? `Their closures are ${set(c(more[0]))} and ${set(c(more[1]))}. The closure of the union ${set(more[0] | more[1])} is ${set(c(more[0] | more[1]))}, and ${and(elements(c(more[0] | more[1]) & ~(c(more[0]) | c(more[1]))))} is in neither of the two.`
                    : "In your family c(A ∪ B) = c(A) ∪ c(B) for all A and B. This is so because the union of two closed sets is always closed."}
                </p>
              </>
            ) : show === "keys" ? (
              <>
                <p className="big">{keys.length ? `${count(keys.length, "key")} will do.` : "No key is needed."}</p>
                <p>
                  {keys.length
                    ? keys.map(({ from, x }) => (from ? `Whoever has ${and(elements(from))} must have ${letters[x]}.` : `${letters[x]} must always be there: a key without places.`)).join(" ")
                    : "Every subset is closed."}
                </p>
                <p>{keys.length > 0 && "For all other arguments let each key return its first argument. Then the closed sets are exactly the subalgebras."}</p>
              </>
            ) : (
              <>
                <p className="big">Every set has a smallest closed set around it.</p>
                <p>{grow.length ? `Closing changes ${and(grow.map((a) => `${set(a)} to ${set(c(a))}`))}.` : "Every set is closed, and closing changes nothing."} The intersections of closed sets are closed, and the whole set is closed.</p>
              </>
            )}
          </div>
          {show === "family" && (
            <p className="hands__acts">
              <button type="button" className="btn btn--primary" disabled={bad === undefined} onClick={() => own.set({ closed: completed(closed) })}>
                Add what is missing
              </button>
            </p>
          )}
        </div>
      </div>
    </>
  );
}
