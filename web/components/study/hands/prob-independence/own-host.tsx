"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { gcd } from "../numbers";
import { Fr, Say } from "../prob-shared/parts";
import "../prob-chance/chance.css";
import "./independence.css";

const HOSTS = [
  { name: "yesterday's host", h: [5, 10, 0] },
  { name: "today's host", h: [5, 5, 5] },
  { name: "a lazy one", h: [10, 10, 0] },
  { name: "a kind one", h: [0, 10, 0] },
];
const Part = ({ n, d }: { n: number; d: number }) => <Fr n={n / gcd(n, d)} d={d / gcd(n, d)} />;

/** A host is three numbers: how often door 3 is opened if the prize is behind door 1, 2, 3. What the news leaves, and what it says about the doors 1 and 2. */
export default function OwnHost() {
  const [h, be] = useState(HOSTS[0].h);
  const all = h[0] + h[1];
  const W = 98;
  const bar = all ? (294 * h[0]) / all : 0;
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
        <svg viewBox="0 0 330 246" className="art" role="img" aria-label="Above, a column for each place of the prize, with the part in which door 3 is opened below. Underneath, what the news leaves, enlarged to one unit.">
          {h.map((v, i) => {
            const t = (120 * v) / 10;
            return (
              <g key={i}>
                <rect className="pc-cell" x={18 + W * i} y={22} width={W - 3} height={120 - t} />
                {v > 0 && <rect className={i < 2 ? "pc-heap" : "pi-gone"} x={18 + W * i} y={142 - t} width={W - 3} height={t} />}
                <text className="pc-tick" x={18 + W * i + W / 2} y={14}>prize at {i + 1}</text>
              </g>
            );
          })}
          <text className="pc-name" x={18} y={172}>you see door 3, open and empty</text>
          {all > 0 && (
            <>
              {h[0] > 0 && <rect className="pc-heap" x={18} y={184} width={Math.max(0, bar - (h[1] ? 2 : 3))} height={34} />}
              {h[1] > 0 && <rect className="pc-heap" x={18 + bar} y={184} width={291 - bar} height={34} />}
              {h[0] > 0 && <text className="pc-tick pc-tick--on" x={18 + bar / 2} y={238}>door 1</text>}
              {h[1] > 0 && <text className="pc-tick pc-tick--on" x={18 + (bar + 291) / 2} y={238}>door 2</text>}
            </>
          )}
        </svg>
        <Say tall={11} narrow={17}>
          {all === 0 ? (
            <p className="big">This host never shows you an empty room behind door 3.</p>
          ) : (
            <>
              <p className="big">{h[0] === h[1] ? "Stay or change, it is all the same." : h[0] < h[1] ? "Better change." : "Better stay."}</p>
              <p>
                Your door has the chance <Part n={h[0]} d={all} />, and door 2 has <Part n={h[1]} d={all} />.
              </p>
              <p>{h[2] ? "The dashed part is crossed out. There you would have seen the prize. Change this number, and nothing happens below." : h[0] * h[1] === 0 ? "This host has told you everything." : "Only the proportion of the first two numbers counts."}</p>
            </>
          )}
        </Say>
      </div>
    </>
  );
}
