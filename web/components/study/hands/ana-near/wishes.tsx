"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { some } from "../numbers";
import { all } from "./lamps";
import "./near.css";

const [W, L, R] = [960, 60, 900];
const X = (inverse: number) => R - inverse * (R - L);
const Hop = ({ from, to, y, up, kind }: { from: number; to: number; y: number; up: 1 | -1; kind: "a" | "b" }) =>
  Math.abs(from - to) < 1 ? null : <path className={`hop hop-${kind}`} d={`M${from} ${y}Q${(from + to) / 2} ${y - up * Math.min(80, Math.abs(from - to) * 0.45)} ${to} ${y}`} />;

/** Two walks along the lamps: do they wish for the same point, and how far apart are the points they wish for? */
export default function Wishes() {
  const [k, setK] = useState(5);
  const [i, setI] = useState(0);
  const [j, setJ] = useState(2);
  const walks = all(k);
  const [a, b] = [walks[i], walks[j]];
  const [p, q] = [a.goal(k), b.goal(k)];
  const apart = (n: number) => some(Math.abs(1 / a.at(n) - 1 / b.at(n)));
  const y = 112;
  const dots = (at: (n: number) => number) => Array.from({ length: 30 }, (_, n) => X(1 / at(n + 1)));
  const none = p === null || q === null;
  const row = (at: number, on: (n: number) => void, name: string) => <Choose names={walks.map((w) => w.name)} at={at} on={on} label={name} />;
  return (
    <>
      <p>
        Choose two walks along the lamps. In the first three the <i>n</i>th lamp is <i>n</i>, 2<i>n</i> or <i>n</i>². The lamp <i>k</i> is <Scrub value={k} min={1} max={9} px={26} label="The lamp k" on={setK} />.
      </p>
      <div className="wishes">
        <span className="lab ink-a">the first</span>
        {row(i, setI, "The first walk")}
        <span className="lab ink-b">the second</span>
        {row(j, setJ, "The second walk")}
      </div>
      <svg viewBox={`0 0 ${W} 214`} className="art" role="img" aria-label="Both walks on a line, where lamp n stands at the distance 1/n from the horizon">
        <path className="axis" d={`M${L - 20} ${y}H${R}`} />
        {[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 17, 20, 25, 30, 40, 60, 100].map((n) => (
          <path key={n} className="axis" d={`M${X(1 / n)} ${y - 5}v10`} />
        ))}
        {([a, b] as const).map((w, o) => {
          const d = dots(w.at);
          return d.slice(1).map((x, n) => <Hop key={`${o}${n}`} from={d[n]} to={x} y={y} up={o ? -1 : 1} kind={o ? "b" : "a"} />);
        })}
        {[1, 2, 3, 5].map((n) => (
          <text key={n} x={X(1 / n)} y={y + 30} className="num--goal over">
            {n}
          </text>
        ))}
        <circle className="hole" cx={R} cy={y} r={9} />
        <text x={R - 4} y={y - 24}>
          horizon
        </text>
        {p !== null && p > 0 && <circle className="dot-a" cx={X(p)} cy={y} r={9} />}
        {q !== null && q > 0 && <circle className="dot-b" cx={X(q)} cy={y} r={p === q ? 14 : 9} style={{ fillOpacity: 0 }} />}
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6.6em" } as React.CSSProperties}>
        <p className="big">
          {none ? `${p === null && q === null ? "Neither walk settles" : p === null ? "The first walk does not settle" : "The second walk does not settle"}, so it is no wish.` : p === q ? "Both wish for the same point." : <>They wish for two different points, at the distance {p === 1 || q === 1 ? "1" : <span className="fr"><sup>1</sup>⁄<sub>{k}</sub></span>}.</>}
        </p>
        <p>
          The distance between their <i>n</i>th lamps is {apart(1)} for <i>n</i> = 1, {apart(10)} for <i>n</i> = 10 and {apart(1000)} for <i>n</i> = 1000.{" "}
          {none ? `The walk to and fro comes to lamp 1 and to lamp ${k} again and again, and these two always have the same distance. So, however late one begins, not all terms are close to each other.` : p === q ? (p ? `This point is no new one. It is lamp ${k}.` : "In both walks 1 divided by the lamp goes to 0, so both go to the horizon. The two sequences count as one new point.") : `These numbers tend to the distance of the horizon from lamp ${k}, for one walk goes to the horizon and the other stays.`}
        </p>
      </div>
    </>
  );
}
