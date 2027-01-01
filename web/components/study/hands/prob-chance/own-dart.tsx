"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { Fr, Say } from "../prob-shared/parts";
import { LIMIT, START, answer, many, step, stops, type Dart } from "./dart";
import "./chance.css";

const GIVEN = [
  { name: "a third", p: 1 / 3 },
  { name: "one over pi", p: 1 / Math.PI },
  { name: "one half", p: 1 / 2 },
  { name: "one in a hundred", p: 1 / 100 },
];
const X = (t: number) => 14 + 302 * t;
const coin = () => Math.random() < 0.5;

/** Any chance from one coin: the stick is halved until the mark is outside of the piece that is left. */
export default function OwnDart() {
  const [p, mark] = useState(GIVEN[0].p);
  const [row, go] = useState<Dart[]>([START]);
  const [sum, count] = useState({ runs: 0, yes: 0, tosses: 0 });
  const svg = useRef<SVGSVGElement>(null);
  const now = row[row.length - 1];
  const says = answer(now, p);
  const given = says === null && now.tosses >= LIMIT;
  const put = (v: number) => {
    mark(clamp(v, 0.005, 0.995));
    go([START]);
    count({ runs: 0, yes: 0, tosses: 0 });
  };
  const toss = () => {
    if (says !== null || given) return go([START, step(START, coin())]);
    go([...row, step(now, coin())]);
  };
  const shown = row.slice(-7);
  const ends = stops(p, 12);
  const yes = ends.filter((d) => d.yes).slice(0, 4);
  const more = yes.reduce((a, d) => a + d.b - d.a, 0) < p;
  return (
    <>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.p === p)} on={(i) => put(GIVEN[i].p)} label="The chance that you want" />
      <div className="duo">
        <div>
          <svg ref={svg} viewBox="0 0 330 250" className="art" role="group" aria-label="The stick from 0 to 1 with your mark, and below it the pieces that are left after each toss. At the bottom are the nine longest pieces at which one stops, one for each length from 1/2 to 1/512.">
            <path className="pc-mean" d={`M${X(p).toFixed(1)} 30V236`} />
            {shown.map((d, i) => (
              <g key={i}>
                <path className="pc-floor" d={`M${X(0)} ${58 + 22 * i}H${X(1)}`} style={{ opacity: 0.25 }} />
                <rect className={answer(d, p) === null ? "pc-cell pc-cell--high" : "pc-heap"} x={X(d.a)} y={50 + 22 * i} width={X(d.b) - X(d.a)} height={16} rx={Math.min(2, (X(d.b) - X(d.a)) / 4)} />
                {X(d.b) - X(d.a) < 3 && <path className="pc-foot" d={`M${X((d.a + d.b) / 2)} ${50 + 22 * i}l-3 -5h6z`} />}
              </g>
            ))}
            {ends.slice(0, 9).map((d) => {
              const gap = Math.min(0.6, (X(d.b) - X(d.a)) / 10);
              return <rect key={d.tosses} className={d.yes ? "pc-heap" : "pc-cell"} x={X(d.a) + gap} y={212} width={X(d.b) - X(d.a) - 2 * gap} height={18} />;
            })}
            {ends.slice(0, 3).map((d) => (
              <text key={d.tosses} className="pc-tick" x={X((d.a + d.b) / 2)} y={246}>{["½", "¼", "⅛"][d.tosses - 1]}</text>
            ))}
            <path className="pc-floor" d={`M${X(0)} 26H${X(1)}`} />
            <Grip svg={svg} x={X(p)} y={26} now={Math.round(100 * p)} min={0} max={100} says={dec(p, 3)} kind="b" label="The chance that you want" move={(x) => put(Math.round(((x - 14) / 302) * 200) / 200)} nudge={(d) => put(Math.round(200 * p + d) / 200)} />
          </svg>
          <div className="hands__acts">
            <button type="button" className="btn" onClick={toss}>{says !== null || given ? "Throw a new dart" : now.tosses ? "Toss again" : "Toss the coin"}</button>
            <button type="button" className="btn" onClick={() => { const m = many(p, 1000, coin); count({ runs: sum.runs + 1000, yes: sum.yes + m.yes, tosses: sum.tosses + m.tosses }); }}>A thousand darts</button>
          </div>
        </div>
        <Say tall={15} narrow={24}>
          <p className="big">{says === null ? (given ? "This dart stays undecided." : now.tosses ? "The mark is still in the piece." : `Say yes with the chance ${dec(p, 3)}.`) : says ? "Yes: the piece that is left lies to the left of the mark." : "No: the piece that is left lies to the right of the mark."}</p>
          <p>{now.tosses ? `Tosses: ${now.word}. ${given ? `The rule would go on, but this drawing ends after ${LIMIT} tosses.` : says === null ? "The rule does not let you stop yet." : "Where the dart lies exactly, nobody will ever know, and it does not matter."}` : "Pull the mark where you like, and toss. Heads is the right half, tails is the left one."}</p>
          <p>
            At the bottom are the nine longest pieces in which a dart can stop, one of each length. Shorter and shorter ones follow towards the mark. Without a limit, yes has the chance {yes.map((d, i) => <span key={d.tosses}>{i > 0 && " + "}<Fr n={1} d={2 ** d.tosses} /></span>)}{more ? " + …" : "."}
          </p>
          {sum.runs > 0 && <p>Of {sum.runs} darts that came to an end within {LIMIT} tosses, {sum.yes} said yes, a share of {dec(sum.yes / sum.runs, 3)}. They took {dec(sum.tosses / sum.runs, 2)} tosses on average.</p>}
        </Say>
      </div>
    </>
  );
}
