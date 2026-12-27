"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { Say, graph, round } from "../prob-shared/parts";
import { answer, logChance, sigma, type Pupil } from "./sigma";

const pupils = (hours: number[], results: string): Pupil[] => hours.map((h, i) => ({ hours: h, passed: results[i] === "p" }));
const GIVEN = [
  { name: "one mistake", of: pupils([1, 2, 3, 4], "fpfp") },
  { name: "the four of the text", of: pupils([1, 2, 3, 4], "ffpp") },
  { name: "both results at the border", of: pupils([1, 3, 3, 5], "ffpp") },
  { name: "all passed", of: pupils([1, 2, 3, 4], "pppp") },
  { name: "the same hours", of: pupils([3, 3, 3, 3], "fppp") },
];
const [X, Y] = [(h: number) => 45 + h * 64, (c: number) => 270 - c * 210];
const key = (all: Pupil[]) => all.map((p) => `${p.hours}${+p.passed}`).join();

/** A number, with "about" where it is rounded. */
const about = (x: number, places = 2) => `${Math.abs(x * 10 ** places - Math.round(x * 10 ** places)) < 1e-6 ? "" : "about "}${dec(x, places)}`;

function Said({ all }: { all: Pupil[] }) {
  const a = answer(all);
  if (a.kind === "same")
    return (
      <>
        <p className="big">No curve is the best.</p>
        <p>All have {a.passed ? "passed" : "failed"}. The product grows as long as the curve moves {a.passed ? "up towards 1" : "down towards 0"} above all four, and it never reaches 1.</p>
      </>
    );
  if (a.kind === "parted")
    return (
      <>
        <p className="big">No curve is the best.</p>
        <p>
          {a.on
            ? `At ${dec(a.at, 0)} ${a.at === 1 ? "hour" : "hours"} there are both results, and elsewhere those with more hours ${a.up ? "passed" : "failed"} and those with fewer ${a.up ? "failed" : "passed"}. Let the curve keep the right height at ${dec(a.at, 0)} and become steeper. Then the product rises towards ${about(a.most)} and never reaches it.`
            : `All with more than ${dec(a.at, a.at % 1 ? 1 : 0)} hours ${a.up ? "passed" : "failed"}, and all with fewer ${a.up ? "failed" : "passed"}. Let the curve have the height one half there and become steeper. Then the product rises towards 1 and never reaches it.`}
        </p>
      </>
    );
  const chance = Math.exp(logChance(all, a.a, a.b));
  if (a.many)
    return (
      <>
        <p className="big">Many curves are the best.</p>
        <p>
          All have learnt equally long. Every curve with the height {about(sigma(a.a))} at {all[0].hours} {all[0].hours === 1 ? "hour" : "hours"} gives the greatest product, {about(chance)}. The data say nothing about the slope.
        </p>
      </>
    );
  return (
    <>
      <p className="big">
        One curve is the best, with <i>b</i> {Math.abs(a.b) < 1e-9 ? "= 0" : `≈ ${dec(a.b)}`}.
      </p>
      <p>
        It gives the {all.length} results together a chance of {about(chance, 3)}. The predicted chances, rounded, are {all.map((p) => dec(sigma(a.a + a.b * p.hours))).join(", ")}. Before rounding they have the sum {all.filter((p) => p.passed).length}, the number of those who passed.
      </p>
    </>
  );
}

/** Four pupils: pull them sideways for the hours, and up or down for the result. */
export default function OwnResults() {
  const svg = useRef<SVGSVGElement>(null);
  const [all, put] = useState(GIVEN[0].of);
  const a = answer(all);
  const change = (i: number, p: Partial<Pupil>) => put(all.map((q, j) => (j === i ? { ...q, ...p } : q)));
  const curves =
    a.kind === "best"
      ? [(h: number) => sigma(a.a + a.b * h)]
      : a.kind === "same"
        ? [1, 2.2, 4].map((t) => () => sigma(a.passed ? t : -t))
        : [1, 3, 12].map((b) => (h: number) => {
            const k = all.filter((p) => p.hours === a.at && p.passed).length;
            return sigma((a.on ? Math.log(k / (a.on - k)) : 0) + (a.up ? b : -b) * (h - a.at));
          });
  return (
    <>
      <p>Pull a pupil sideways to change the hours, and up to “passed” or down to “failed”.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => key(g.of) === key(all))} on={(i) => put(GIVEN[i].of)} label="Results to begin with" />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 600 350" className="art" role="img" aria-label={all.map((p) => `${p.hours} hours, ${p.passed ? "passed" : "failed"}`).join("; ")}>
          <path className="axis" d={`M20 ${Y(0)}H580`} />
          <path className="guide" d={`M20 ${Y(1)}H580`} />
          {[0, 2, 4, 6, 8].map((h) => (
            <text key={h} x={X(h)} y={336}>
              {h}
            </text>
          ))}
          <text x={20} y={Y(1) - 26} data-start="">
            passed
          </text>
          {curves.map((c, i) => (
            <path key={i} className={i === curves.length - 1 ? "pb-line" : "pb-line pb-line--pale"} d={graph(c, -0.35, 8.35, X, Y, -1, 2, 300)} />
          ))}
          {all.map((p, i) => {
            const under = all.slice(0, i).filter((q) => q.hours === p.hours && q.passed === p.passed).length;
            return (
              <Grip
                key={i}
                svg={svg}
                x={X(p.hours)}
                y={Y(+p.passed) + (p.passed ? 20 : -20) * under}
                now={p.hours}
                says={`${p.hours} ${p.hours === 1 ? "hour" : "hours"}, ${p.passed ? "passed" : "failed"}`}
                kind={p.passed ? "a" : "b"}
                label={`Pupil ${i + 1}`}
                move={(x, y) => change(i, { hours: clamp(Math.round((x - 45) / 64), 0, 8), passed: y < Y(0.5) })}
                nudge={(d, upright) => change(i, upright ? { passed: d > 0 } : { hours: clamp(p.hours + d, 0, 8) })}
              />
            );
          })}
        </svg>
        <Say tall={12.1} narrow={16.4}>
          <Said all={all} />
        </Say>
      </div>
    </>
  );
}
