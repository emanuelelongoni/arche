"use client";

import { kept } from "../kit";
import { Choose, Say, Up, count } from "../ring-shared/parts";
import { COLOURS, divide, total, type String_ } from "./colours";
import "./own-string.css";

/** The group of colours, and how many beads there are of each. */
const own = kept<{ g: number; s: String_ }>({ g: 2, s: [0, 4, 0, 4] });
const MOST = 12;
/** For each group a string with which something happens. */
const FIRST: String_[] = [
  [1, 4],
  [0, 3, 3],
  [0, 4, 0, 4],
  [0, 2, 2, 2],
];

function Beads({ s, names, on }: { s: String_; names: string[]; on?: (k: number) => void }) {
  return s.flatMap((n, k) =>
    Array.from({ length: n }, (_, i) =>
      on ? (
        <button key={`${k}${i}`} type="button" className="bead" data-c={k} aria-label={`Take away a bead of the colour ${names[k]}`} onClick={() => on(k)}>
          {k ? names[k] : ""}
        </button>
      ) : (
        <span key={`${k}${i}`} className="bead" data-c={k}>
          {k ? names[k] : ""}
        </span>
      ),
    ),
  );
}

/** A string of prime ideals, known by their colours. The fewest and the most irreducible factors stand below it. */
export default function OwnString() {
  const { g, s } = own.use();
  const group = COLOURS[g];
  const n = s.reduce((a, b) => a + b, 0);
  const add = (k: number, d: number) => own.set({ s: s.map((x, i) => (i === k ? x + d : x)) });
  const cut = divide(group, s);
  const missing = group.names.findIndex((_, k) => group.add(total(group, s), k) === 0);
  const few = cut?.few.length ?? 0;
  const many = cut?.many.length ?? 0;
  return (
    <Up>
      <p>A string of your own. All beads of one colour stand for the same prime ideal. Touch a bead to take it away.</p>
      <Choose names={COLOURS.map((c) => c.name)} at={g} on={(i) => own.set({ g: i, s: FIRST[i] })} label="The group of the colours" />
      <div className="beads" role="group" aria-label="The string">
        <Beads s={s} names={group.names} on={(k) => add(k, -1)} />
        {!n && <i>the empty string</i>}
      </div>
      <p className="ringacts">
        {group.names.map((name, k) => (
          <button key={name} type="button" disabled={n >= MOST} onClick={() => add(k, 1)}>
            one more {k ? <i>{name}</i> : name}
          </button>
        ))}
      </p>
      <Say high="13em">
        {!cut ? (
          <>
            <p className="big">This string belongs to no element.</p>
            <p>
              The product of its colours is not white. {n < MOST ? <>With one more bead of the colour <i>{group.names[missing]}</i> it is.</> : "Take a bead away."}
            </p>
          </>
        ) : !n ? (
          <p className="big">The empty string belongs to the units.</p>
        ) : (
          <>
            <p className="big">{few === many ? `Every factorisation has ${count(few, "factor")}.` : `One factorisation has ${count(few, "factor")}, and another one has ${many}.`}</p>
            {(few === many ? [cut.few] : [cut.few, cut.many]).map((all, i) => (
              <div key={i} className="beads beads--cut">
                {all.map((t, k) => (
                  <span key={k}>
                    <Beads s={t} names={group.names} />
                  </span>
                ))}
              </div>
            ))}
            <p>
              {few < many
                ? "The same beads, divided into minimal white strings in two ways."
                : g === 0
                  ? "One white bead or two others: with two colours nothing else is minimal. Add beads as you like, the number of factors stays determined."
                  : "Here the number is determined. Add beads, and see whether it stays so."}
            </p>
          </>
        )}
      </Say>
    </Up>
  );
}
