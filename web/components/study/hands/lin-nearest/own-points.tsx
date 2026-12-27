"use client";

import { useRef } from "react";
import { Choose, Grip, Scrub, kept } from "../kit";
import { clamp } from "../numbers";
import { say } from "../lin-det/parts";
import { QQ, q, type Q } from "../lin-shared/exact";
import { Combination, Ratio } from "../lin-shared/parts";
import { Pair } from "./parts";
import { best, cost, errors, minus, num, tests, type Line, type P2 } from "./right";

const GIVEN: { name: string; pts: P2[] }[] = [
  { name: "the three points", pts: [[0, 0], [1, 1], [2, 1]] },
  { name: "nearly level", pts: [[0, 2], [2, 3], [4, 2]] },
  { name: "on one line", pts: [[0, 3], [1, 2], [3, 0]] },
  { name: "all above one place", pts: [[2, 0], [2, 1], [2, 3]] },
];
/** The reader's own points, and their line y = c + dx. */
const own = kept<{ pts: P2[]; line: Line }>({ pts: GIVEN[0].pts, line: { c: q(0), d: q(1, 2) } });
const [OX, OY, U] = [70, 350, 85];
const [LEFT, RIGHT] = [-0.6, 4.6];
const at = (x: number, y: number) => `${(OX + x * U).toFixed(1)} ${(OY - y * U).toFixed(1)}`;
const height = ({ c, d }: Line, x: number) => num(c) + num(d) * x;
const Rule = ({ line: { c, d } }: { line: Line }) => (
  <>
    <i>y</i> = <Combination of={[{ c }, { c: d, v: <i>x</i> }]} />
  </>
);
const Paper = ({ svg, label, children }: { svg: React.RefObject<SVGSVGElement | null>; label: string; children: React.ReactNode }) => (
  <svg ref={svg} viewBox="0 0 480 420" className="art art--square" role="group" aria-label={label}>
    <svg x={0} y={0} width={480} height={420} viewBox="0 0 480 420" overflow="hidden">
      <path className="axis" d={`M0 ${OY}H480M${OX} 0V420`} />
      {[1, 2, 3, 4].map((n) => (
        <path key={n} className="axis" d={`M${OX + n * U} ${OY - 4}v8M${OX - 4} ${OY - n * U}h8`} />
      ))}
    </svg>
    {children}
  </svg>
);

/** A line laid through the reader's own points by hand (`line`), and two points above one place, for which many lines are best (`many`). */
export default function OwnPoints({ show = "line" }: { show?: "line" | "many" }) {
  return show === "line" ? <OneLine /> : <Many />;
}

function OneLine() {
  const svg = useRef<SVGSVGElement>(null);
  const { pts, line } = own.use();
  const good = best(pts);
  const [one, two] = tests(pts, line);
  const [now, least] = [cost(pts, line), cost(pts, good)];
  const done = !one[0] && !two[0];
  const stacked = pts.every((p) => p[0] === pts[0][0]);
  const e = errors(pts, line);
  const point = (i: number) => {
    const [x, y] = pts[i];
    const put = (a: number, b: number) => {
      const n: P2 = [clamp(Math.round(a), 0, 4), clamp(Math.round(b), 0, 4)];
      if (n.join() !== pts[i].join()) own.set({ pts: pts.map((p, j) => (j === i ? n : p)) });
    };
    return { x: OX + x * U, y: OY - y * U, now: x, min: 0, max: 4, says: `${x} and ${y}`, move: (a: number, b: number) => put((a - OX) / U, (OY - b) / U), nudge: (d: number, up: boolean) => (up ? put(x, y + d) : put(x + d, y)) };
  };
  // The line is held at x = 0 and at x = 4, in quarter steps.
  const [l, r] = [line.c, QQ.add(line.c, QQ.mul(line.d, q(4)))];
  const end = (which: "l" | "r") => {
    const h = which === "l" ? l : r;
    const put = (n: number) => {
      const k = q(clamp(n, -2, 18), 4);
      if (k.join() === h.join()) return;
      const [a, b] = which === "l" ? [k, r] : [l, k];
      own.set({ line: { c: a, d: QQ.mul(minus(b, a), q(1, 4)) } });
    };
    return { x: which === "l" ? OX : OX + 4 * U, y: OY - num(h) * U, now: num(h), min: -0.5, max: 4.5, says: `height ${h[0]}/${h[1]}`, move: (_: number, y: number) => put(Math.round(((OY - y) / U) * 4)), nudge: (d: number) => put(d > 0 ? Math.floor(num(h) * 4 + 1e-9) + 1 : Math.ceil(num(h) * 4 - 1e-9) - 1) };
  };
  return (
    <>
      <p>Pull the three points where you like. Then pull the two ends of the line, and make the sum of the squares small. Or begin with</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.pts.join() === pts.join())} on={(i) => own.set({ pts: GIVEN[i].pts })} label="Points to begin with" />
      <div className="duo">
        <Paper svg={svg} label={`The points ${pts.map((p) => `(${p.join(", ")})`).join(", ")} and a line`}>
          {pts.map(([x, y], i) => (e[i][0] ? <path key={i} className={e[i][0] > 0 ? "miss miss-up" : "miss"} strokeWidth={4} d={`M${at(x, y)}L${at(x, height(line, x))}`} /> : null))}
          <path className="own-line" d={`M${at(LEFT, height(line, LEFT))}L${at(RIGHT, height(line, RIGHT))}`} />
          <Grip svg={svg} kind="a" label="The line at x = 0" {...end("l")} />
          <Grip svg={svg} kind="a" label="The line at x = 4" {...end("r")} />
          {[0, 1, 2].map((i) => (
            <Grip key={i} svg={svg} kind="b" label={`Point ${i + 1}`} {...point(i)} />
          ))}
        </Paper>
        <div className="duo__say" aria-live="polite" style={{ "--say": "17em" } as React.CSSProperties}>
          <p>
            <Rule line={line} />.
          </p>
          <p className="big">
            In squares the errors add up to <Ratio v={now} />
            {done ? ", and no line does better." : "."}
          </p>
          <p>
            The errors, multiplied with the column of ones: <Ratio v={one} />. With the column of the <i>x</i>: <Ratio v={two} />. {done ? "Two right angles." : one[0] ? `Not both are 0. On the whole your line lies too ${one[0] > 0 ? "low" : "high"}.` : "The height is right on average, but the slope is not."}
          </p>
          {done ? (
            <p>{!least[0] && !stacked ? "Here the equations have a solution, so all errors are 0." : stacked ? "But it is not the only one. All three points lie above one place, and every line through the same point there is just as good." : say("It is the only best line, because the points do not all have the same *x*.")}</p>
          ) : (
            <p className="hands__acts">
              <button type="button" className="drill__link" onClick={() => own.set({ line: good })}>
                Lay it best
              </button>
            </p>
          )}
        </div>
      </div>
    </>
  );
}

const pair = kept({ x: 1, a: 1, b: 3, slope: 0 });
function Many() {
  const svg = useRef<SVGSVGElement>(null);
  const { x, a, b, slope } = pair.use();
  const m = q(a + b, 2);
  const through = (d: Q): Line => ({ d, c: minus(m, QQ.mul(d, q(x))) });
  const line = through(q(slope, 4));
  const good = best([[x, a], [x, b]]);
  const size = ({ c, d }: Line) => QQ.add(QQ.mul(c, c), QQ.mul(d, d));
  const it = line.c.join() === good.c.join() && line.d.join() === good.d.join();
  const draw = (l: Line, kind: string) => <path className={kind} d={`M${at(-1, height(l, -1))}L${at(5, height(l, 5))}`} />;
  const point = (which: "a" | "b") => {
    const y = which === "a" ? a : b;
    const put = (n: number) => clamp(Math.round(n), 0, 4) !== y && pair.set({ [which]: clamp(Math.round(n), 0, 4) });
    return { x: OX + x * U, y: OY - y * U, now: y, min: 0, max: 4, move: (_: number, v: number) => put((OY - v) / U), nudge: (d: number) => put(y + d) };
  };
  return (
    <>
      <p>
        The example, drawn: two measured heights above one place, <i>x</i> = <Scrub value={x} min={0} max={4} px={24} label="The place" on={(x) => pair.set({ x })} />. Pull the heights, and turn the line: slope <Scrub value={slope} min={-8} max={8} px={16} label="Slope of the line" show={(n) => <Ratio v={q(n, 4)} />} on={(slope) => pair.set({ slope })} />
      </p>
      <div className="duo">
        <Paper svg={svg} label={`Two points above ${x}, with the heights ${a} and ${b}, and a line through the middle`}>
          <svg x={0} y={0} width={480} height={420} viewBox="0 0 480 420" overflow="hidden">
            {[-8, -4, -2, 0, 2, 4, 8].map((k) => (
              <g key={k}>{draw(through(q(k, 4)), "guide")}</g>
            ))}
            {draw(line, "own-line")}
          </svg>
          <Grip svg={svg} kind="b" label="The first height" {...point("a")} />
          <Grip svg={svg} kind="b" label="The second height" {...point("b")} />
        </Paper>
        <div className="duo__say" aria-live="polite" style={{ "--say": "14em" } as React.CSSProperties}>
          <p>
            <Rule line={line} /> is best, with the sum of squares <Ratio v={q((a - b) ** 2, 2)} />. So is every line through the point in the middle, except the upright one, which has no equation of this kind.
          </p>
          <p className="big">
            <i>c</i>² + <i>d</i>² = <Ratio v={size(line)} />
          </p>
          <p>
            {it ? (
              "This is the shortest pair of all the best ones."
            ) : (
              <>
                The shortest pair (<i>c</i>, <i>d</i>) is <Pair v={[good.c, good.d]} />, with <Ratio v={size(good)} />.
              </>
            )}{" "}
            {m[0] ? say("It is perpendicular to the kernel, the line of all (*c*, *d*) with ") : "Both heights are 0, so 0 is a best pair."}
            {m[0] ? (
              <>
                <i>c</i>
                {x ? <> + {x === 1 ? "" : x}<i>d</i></> : ""} = 0.
              </>
            ) : null}
          </p>
        </div>
      </div>
    </>
  );
}
