"use client";

import { useState } from "react";
import { gcd, upTo } from "../grp-foundations/groups";
import { lcm } from "../grp-foundations/integers";
import { and } from "../grp-foundations/said";
import "../grp-foundations/parts";
import "../grp-foundations/rows.css";
import "./own-lamps.css";

const LAMPS = [0, 1, 2, 3, 4, 6, 9, 10];
const LAST = 24;
const flashes = (lamp: number, t: number) => (lamp ? t % lamp === 0 : t === 0);

function Row({ on, off, label }: { on: (t: number) => boolean; off?: boolean; label: string }) {
  return (
    <svg viewBox={`0 0 ${(LAST + 1) * 22} 20`} className="art strip__s" data-off={off || undefined} role="img" aria-label={label}>
      {upTo(LAST + 1).map((t) => (
        <circle key={t} cx={(t + 0.5) * 22} cy={10} r={7} data-look={on(t) ? (off === undefined ? "soft" : "on") : undefined} />
      ))}
    </svg>
  );
}

/** Lamps to be switched on: which single lamp flashes when all of them flash? */
export default function OwnLamps() {
  const [lit, light] = useState([4, 6]);
  const [up, down] = [lit.reduce(lcm, 1), lit.reduce(gcd, 0)];
  const together = (t: number) => lit.every((l) => flashes(l, t));
  return (
    <>
      <p>Switch the lamps on and off. Each row shows the seconds from 0 to {LAST}, and lamp 0 flashes only at the beginning.</p>
      <div className="lamps">
        {LAMPS.map((l) => [
          <span key={`b${l}`} className="chips">
            <button type="button" data-look={lit.includes(l) ? "on" : undefined} aria-pressed={lit.includes(l)} aria-label={`Lamp ${l}`} onClick={() => light(lit.includes(l) ? lit.filter((x) => x !== l) : [...lit, l].sort((a, b) => a - b))}>
              {l}
            </button>
          </span>,
          <Row key={`r${l}`} on={(t) => flashes(l, t)} off={!lit.includes(l)} label={l ? `Lamp ${l} flashes every ${l} seconds` : "Lamp 0 flashes once"} />,
        ])}
        <span className="lamps__sum">all</span>
        <Row on={together} label={`All flash together at ${upTo(LAST + 1).filter(together).join(", ")}`} />
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "8.4em" } as React.CSSProperties}>
        <p className="big">{lit.length ? `They flash together exactly when lamp ${up} flashes.` : "No lamp is on, and so every second counts."}</p>
        <p>
          {!lit.length
            ? "“All lamps that are on flash now” is true at each second, for there is none to spoil it. Lamp 1 does the same. It is the supremum of the empty set, the least element."
            : `${up} is the supremum of ${and(lit)}: ${up === 0 ? "only 0 is a multiple of 0" : lit.length === 1 ? "a single lamp is its own best bound" : `${up} is a multiple of each, and it divides every other common multiple`}.${up > LAST ? ` The next common flash after 0 comes only at ${up}.` : ""}`}
        </p>
        <p>
          The infimum is {down}: {!lit.length ? "every number divides 0, which is the greatest element. Here the infimum lies above the supremum." : `the common divisors of ${lit.length > 1 ? "these numbers" : `${lit[0]}`} are just the divisors of ${down}.`}
        </p>
      </div>
    </>
  );
}
