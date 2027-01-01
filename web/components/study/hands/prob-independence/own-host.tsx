"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { gcd } from "../numbers";
import { Fr, Say } from "../prob-shared/parts";
import { sights } from "./host";
import "../prob-chance/chance.css";
import "./independence.css";

const HOSTS = [
  { name: "yesterday's host", h: [5, 10, 0] },
  { name: "today's host", h: [5, 5, 5] },
  { name: "a lazy one", h: [10, 10, 0] },
  { name: "a kind one", h: [0, 10, 0] },
];
const Part = ({ n, d }: { n: number; d: number }) => (n === 0 ? <>0</> : <Fr n={n / gcd(n, d)} d={d / gcd(n, d)} />);
const W = 98;
const TOP = 72;
const LOW = 96;
const AT = 142;

/** A host is three numbers: how often door 3 is opened if the prize is behind door 1, 2, 3. Above, what this host does; below, everything that may be seen, with the chance of door 1 after each sight. The dark part below is always a third. */
export default function OwnHost() {
  const [h, be] = useState(HOSTS[0].h);
  const all = h[0] + h[1];
  const seen = sights(h);
  const other = seen[1];
  return (
    <>
      <Choose names={HOSTS.map((x) => x.name)} at={HOSTS.findIndex((x) => x.h.join() === h.join())} on={(i) => be(HOSTS[i].h)} label="Hosts to begin with" />
      <p>
        My host opens door 3{" "}
        {h.map((v, i) => (
          <span key={i}>
            {i === 2 ? "and " : ""}
            <Scrub value={v} min={0} max={10} px={14} label={`In how many of ten cases door 3 is opened if the prize is behind door ${i + 1}`} on={(w) => be(h.map((x, j) => (j === i ? w : x)))} />
            {i === 0 ? " times in ten if the prize is behind door 1, " : i === 1 ? " times if it is behind door 2, " : " times if it is behind door 3."}
          </span>
        ))}
      </p>
      <div className="duo">
        <svg viewBox="0 0 330 262" className="art" role="img" aria-label={`Above, a column for each place of the prize, with the part in which door 3 is opened below. Underneath, a column for each empty door and one for the prize, as wide as its chance, filled as high as the chance of door 1 after it. The filled part is one third of the whole.`}>
          {h.map((v, i) => {
            const t = (TOP * v) / 10;
            return (
              <g key={i}>
                <rect className="pc-cell" x={18 + W * i} y={22} width={W - 3} height={TOP - t} />
                {v > 0 && <rect className={i < 2 ? "pc-heap" : "pi-gone"} x={18 + W * i} y={22 + TOP - t} width={W - 3} height={t} />}
                <text className="pc-tick" x={18 + W * i + (W - 3) / 2} y={14}>prize at {i + 1}</text>
              </g>
            );
          })}
          <text className="pc-name" x={18} y={AT - 20}>what you may see, and your door after it</text>
          {seen.map((s, i) => {
            if (!s.chance) return null;
            const x = 18 + (291 * seen.slice(0, i).reduce((a, r) => a + r.chance, 0)) / 30;
            const w = (291 * s.chance) / 30;
            const t = (LOW * s.yours) / s.chance;
            return (
              <g key={i}>
                <rect className="pc-cell" x={x} y={AT} width={w} height={LOW - t} />
                {t > 0 && <rect className="pc-heap" x={x} y={AT + LOW - t} width={w} height={t} />}
                {x > 19 && <path className="pc-floor" d={`M${x} ${AT}V${AT + LOW}`} />}
                {w > 50 && <text className={`pc-tick${i ? "" : " pc-tick--on"}`} x={x + w / 2} y={AT + LOW + 18}>{s.empty ? `${s.door} empty` : "the prize"}</text>}
              </g>
            );
          })}
          <path className="pc-mean" d={`M12 ${AT + (LOW * 2) / 3}H315`} />
        </svg>
        <Say tall={13} narrow={20}>
          {all === 0 ? (
            <p className="big">This host never shows you an empty door 3.</p>
          ) : (
            <>
              <p className="big">{h[0] === h[1] ? "Stay or change, it is all the same." : h[0] < h[1] ? "Better change." : "Better stay."}</p>
              <p>
                You see door 3, and it is empty. Your door has the chance <Part n={h[0]} d={all} />, and door 2 has <Part n={h[1]} d={all} />.
              </p>
            </>
          )}
          <p>{other.chance ? <>After an empty door 2 your door would have <Part n={other.yours} d={other.chance} />.</> : "This host never shows you an empty door 2."}{seen[2].chance ? <> And with the chance <Part n={seen[2].chance} d={30} /> you would have seen the prize, behind door 2 or door 3.</> : ""}</p>
          <p>The lower field shows each case as wide as it is likely, filled up to the chance of your door after it. The dashed line is at one third.</p>
          <p>On average over all this your door has <Part n={seen.reduce((a, s) => a + s.yours, 0)} d={30} />.</p>
        </Say>
      </div>
    </>
  );
}
