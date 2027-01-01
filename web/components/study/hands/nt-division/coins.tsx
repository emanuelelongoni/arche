"use client";

import { Choose, Scrub, kept, signed } from "../kit";
import { count } from "./parts";
import { gcd, pay, solve, upTo } from "./whole";
import "./division.css";

const own = kept({ a: 4, b: 7, n: 10 });
const GIVEN = [
  { name: "4 and 7", a: 4, b: 7 },
  { name: "3 and 5", a: 3, b: 5 },
  { name: "a coin of 1", a: 1, b: 6 },
  { name: "both even", a: 4, b: 6 },
];
const coins = (x: number, a: number, y: number, b: number) => (a === b ? `${count(x + y, "coin")} of ${a}` : [x > 0 && `${count(x, "coin")} of ${a}`, y > 0 && `${count(y, "coin")} of ${b}`].filter(Boolean).join(" and ") || "no coin at all");

/** Two coins of the reader's own. An amount that is touched shows its partner. */
export default function Coins() {
  const { a, b, n } = own.use();
  const d = gcd(a, b);
  const top = a * b - a - b;
  const last = d === 1 ? Math.max(top, 0) : 2 * d * 6 - 1;
  const at = Math.min(n, last);
  const put = (x: number, y: number) => own.set({ a: x, b: y, n: Math.min(n, gcd(x, y) === 1 ? Math.max(x * y - x - y, 0) : 12 * gcd(x, y) - 1) });
  const how = pay(a, b, at);
  const partner = top - at;
  const other = d === 1 && partner >= 0 ? partner : null;
  const no = upTo(last + 1).filter((k) => !pay(a, b, k));
  const s = solve(a, b, at);
  return (
    <>
      <p>
        Your coins have the values <Scrub value={a} min={1} max={9} px={26} label="The first coin" on={(v) => put(v, b)} /> and <Scrub value={b} min={1} max={9} px={26} label="The second coin" on={(v) => put(a, v)} />. Touch an amount.
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.a === a && g.b === b)} on={(i) => put(GIVEN[i].a, GIVEN[i].b)} label="Coins to begin with" />
      <div className="nt-cells nt-keep" style={{ "--keep": "290px" } as React.CSSProperties}>
        {upTo(last + 1).map((k) => (
          <button key={k} type="button" data-on={pay(a, b, k) ? "yes" : "no"} data-pair={(k === other && k !== at) || undefined} aria-pressed={k === at} onClick={() => own.set({ n: k })} aria-label={`${k}, ${pay(a, b, k) ? "can be paid" : "cannot be paid"}`}>
            {k}
          </button>
        ))}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "8em" } as React.CSSProperties}>
        <p className="big">{how ? `${at} can be paid: ${coins(how.x, a, how.y, b)}.` : `${at} cannot be paid.`}</p>
        <p>
          {d > 1
            ? `Both coins are multiples of ${d}, so every amount that can be paid is one too. All others cannot be paid, however large they are, and there is no last one.`
            : top < 0
              ? `With a coin of 1 every amount can be paid. The sum of two partners is ${signed(top)}, so of two partners one is always negative.`
              : how
                ? `Its partner is ${top} − ${at} = ${partner}, and that cannot be paid.`
                : `With change it could: ${at} = ${s!.x} · ${a} − ${-s!.y} · ${b}. So the partner ${top} − ${at} = ${partner} can be paid, with ${coins(b - 1 - s!.x, a, -s!.y - 1, b)}.`}
        </p>
        <p>{d === 1 && top >= 0 && `The pale amounts are ${no.length} of the ${last + 1} from 0 to ${top}, exactly one half. Everything above ${top} can be paid.`}</p>
      </div>
    </>
  );
}
