"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { gcd } from "../numbers";
import { Fr, Say, about } from "../prob-shared/parts";
import { between, play, right } from "./cards";
import "./chance.css";

const LAST = 9;
const X = (n: number) => 12 + 34 * (n - 1);
const toss = () => Math.random() < 0.5;
const Part = ({ n, d }: { n: number; d: number }) => <Fr n={n / gcd(n, d)} d={d / gcd(n, d)} />;

/** Two numbers that somebody wrote, and the heaps on which the reader's own number T may fall. Only those from the smaller to just below the larger one help, and they always do. */
export default function OwnCards() {
  const [[a, b], write] = useState([2, 4]);
  const [done, count] = useState({ games: 0, right: 0 });
  const put = (x: number, y: number) => {
    write([x, y]);
    count({ games: 0, right: 0 });
  };
  const more = () => {
    let r = 0;
    for (let i = 0; i < 1000; i++) if (play(a, b, toss)) r++;
    count({ games: done.games + 1000, right: done.right + r });
  };
  const p = right(a, b);
  return (
    <>
      <p>
        I have written <Scrub value={a} min={1} max={b - 1} px={22} label="The smaller number" on={(v) => put(v, b)} /> and <Scrub value={b} min={a + 1} max={LAST} px={22} label="The larger number" on={(v) => put(a, v)} />. You do not know this.
      </p>
      <div className="duo">
        <div>
          <svg viewBox="0 0 320 176" className="art" role="img" aria-label={`The chances of T from 1 to ${LAST}, each half of the one before. Those from ${a} to ${b - 1} are dark.`}>
            {Array.from({ length: LAST }, (_, i) => i + 1).map((n) => {
              const h = 130 / 2 ** (n - 1);
              return (
                <g key={n}>
                  <rect className={n >= a && n < b ? "pc-heap" : "pc-cell"} x={X(n)} y={148 - h} width={28} height={h} rx={Math.min(2, h / 2)} />
                  <text className={`pc-tick${n === a || n === b ? " pc-tick--on" : ""}`} x={X(n) + 14} y={168}>{n}</text>
                </g>
              );
            })}
            <path className="pc-floor" d="M6 148H316" />
            <path className="pc-mean" d={`M${X(a) - 3} 12V148M${X(b) - 3} 12V148`} />
            <text className="pc-name pc-name--end" x={314} y={24}>where T falls</text>
          </svg>
          <div className="hands__acts">
            <button type="button" className="btn" onClick={more}>
              {done.games ? "Play a thousand more" : "Play a thousand games"}
            </button>
          </div>
        </div>
        <Say tall={11} narrow={17}>
          <p className="big">
            You are right with the chance <Part {...p} />, {about((100 * p.n) / p.d, 1)} per cent.
          </p>
          <p>
            With the chance <Part {...between(a, b)} /> your T falls on a dark heap, and then you are right for both cards. Otherwise you are right for one of the two.
          </p>
          <p>{done.games ? `In ${done.games} games you were right ${done.right} times.` : "Would you believe it without playing?"}</p>
        </Say>
      </div>
    </>
  );
}
