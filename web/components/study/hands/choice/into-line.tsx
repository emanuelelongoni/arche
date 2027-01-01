"use client";

import { useState } from "react";
import { decide, direct, levels, open, order, type Order } from "./ordering";
import "./choice.css";

const THINGS = ["shirt", "socks", "trousers", "belt", "shoes"];
const START = order(5, [
  [1, 4],
  [2, 4],
  [2, 3],
]);
const many = (o: Order) => o.flat().filter(Boolean).length;

/** A partial order of five things. The reader compares two at a time until all stand in one line. */
export default function IntoLine() {
  const [way, setWay] = useState([START]);
  const [said, setSaid] = useState("");
  const now = way[way.length - 1];
  const left = open(now);
  const level = levels(now);
  const at = THINGS.map((_, i) => {
    const row = THINGS.map((_, j) => j).filter((j) => level[j] === level[i]);
    return [62 + 129 * level[i], 105 + 66 * (row.indexOf(i) - (row.length - 1) / 2)];
  });
  const put = (a: number, b: number) => {
    const next = decide(now, a, b);
    const more = many(next) - many(now) - 1;
    setWay([...way, next]);
    setSaid(`You have put the ${THINGS[a]} before the ${THINGS[b]}. ${more === 0 ? "" : more === 1 ? "This has settled one other pair too." : `This has settled ${more} other pairs too.`}`);
  };
  return (
    <>
      <svg viewBox="0 0 640 210" className="art inline" role="img" aria-label={`Arrows lead ${direct(now).map(([a, b]) => `from ${THINGS[a]} to ${THINGS[b]}`).join(", ")}.`}>
        {direct(now).map(([a, b]) => {
          const [[x, y], [u, v]] = [at[a], at[b]];
          const [p, q] = [x + 48, u - 50];
          const m = (p + q) / 2;
          // An arrow over more than one step goes round what stands between.
          const far = level[b] - level[a] > 1 && Math.abs(v - y) < 20;
          const bow = far ? -58 : 0;
          return <path key={`${a}${b}`} className="inline__arrow" d={`M${p} ${y}C${m} ${y + bow} ${m} ${v + bow} ${q} ${v}M${q - 9} ${v - 6}L${q} ${v}L${q - 9} ${v + 6}`} />;
        })}
        {THINGS.map((t, i) => (
          <g key={t}>
            <rect className="inline__thing" x={at[i][0] - 47} y={at[i][1] - 20} width="94" height="40" rx="20" data-done={!left.length || undefined} />
            <text className="inline__name" x={at[i][0]} y={at[i][1] + 6} data-done={!left.length || undefined}>
              {t}
            </text>
          </g>
        ))}
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "5em" } as React.CSSProperties}>
        <p className="big">{left.length ? (left.length === 1 ? "One pair is not yet compared." : `${left.length} pairs are not yet compared.`) : "All five stand in one line."}</p>
        <p>{left.length ? said || "What do you put on first? Decide about one pair after the other." : `${said} Now nothing is left to decide, and the order cannot be continued.`}</p>
      </div>
      <div className="inline__pairs">
        {left.map(([a, b]) => (
          <div key={`${a}${b}`} role="group" aria-label={`${THINGS[a]} or ${THINGS[b]}`}>
            {[
              [a, b],
              [b, a],
            ].map(([p, q]) => (
              <button key={p} type="button" onClick={() => put(p, q)} aria-label={`${THINGS[p]} before ${THINGS[q]}`}>
                {THINGS[p]} first
              </button>
            ))}
          </div>
        ))}
      </div>
      <div className="hands__acts">
        <button
          type="button"
          className="drill__link"
          onClick={() => {
            setWay([START]);
            setSaid("");
          }}
        >
          Begin again
        </button>
      </div>
    </>
  );
}
