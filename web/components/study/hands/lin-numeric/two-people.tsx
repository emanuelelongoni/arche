"use client";

import { useRef, useState } from "react";
import { Choose, Grip, kept } from "../kit";
import { clamp, dec } from "../numbers";
import { unit, type Vec } from "../lin-svd/plane";
import { factor, len, stairs } from "./calc";

/** The directions of the lines 4x + y = 9 and x + 3y = 5, in degrees. */
const FIRST = { clara: (Math.atan2(4, -1) * 180) / Math.PI, hugo: (Math.atan2(1, -3) * 180) / Math.PI };
const GIVEN = [
  { name: "The first pair", ...FIRST, other: false },
  { name: "Nearly parallel", clara: 133, hugo: 137, other: false },
  { name: "At right angles", clara: 120, hugo: 30, other: false },
];
/** The two lines of the reader, through the solution, and who solves for which unknown. */
const own = kept({ ...FIRST, other: false });
/** The error neither grows nor shrinks. For lines in whole degrees this is so only if they mirror each other. */
const even = (f: number) => Math.abs(Math.abs(f) - 1) < 5e-4;
const [W, CX, CY, S] = [460, 230, 200, 80];
const X = (x: number) => CX + x * S;
const Y = (y: number) => CY - y * S;
const line = (deg: number) => {
  const [x, y] = unit(deg);
  return `M${X(-6 * x)} ${Y(-6 * y)}L${X(6 * x)} ${Y(6 * y)}`;
};

function Field({ points, start, move }: { points: Vec[]; start: Vec; move: (v: Vec) => void }) {
  const { clara, hugo } = own.use();
  const svg = useRef<SVGSVGElement>(null);
  const put = (x: number, y: number) => move([clamp(Math.round(x * 20) / 20, -2.6, 2.6), clamp(Math.round(y * 20) / 20, -2.2, 2.2)]);
  const tilt = (key: "clara" | "hugo", kind: "a" | "b", name: string) => {
    const v = own.now()[key];
    const [x, y] = unit(v);
    const r = 2.1;
    const set = (d: number) => own.set({ [key]: ((Math.round(d) % 180) + 180) % 180 });
    return <Grip svg={svg} x={X(r * x)} y={Y(r * y)} now={Math.round(v)} min={0} max={179} says={`${dec(v, 0)} degrees`} kind={kind} label={`Turn ${name} line`} move={(px, py) => set((Math.atan2(CY - py, px - CX) * 180) / Math.PI)} nudge={(d) => set(v + d)} />;
  };
  return (
    <svg ref={svg} viewBox={`0 0 ${W} 400`} className="art art--square" role="group" aria-label="Two lines that cross in the solution, and the way of the point">
      <defs>
        <clipPath id="two-people-field">
          <rect x={0} y={0} width={W} height={400} />
        </clipPath>
      </defs>
      <g clipPath="url(#two-people-field)">
        <path className="hop hop-a" d={line(clara)} />
        <path className="hop hop-b" d={line(hugo)} />
        <path className="goal" d={`M${points.map(([x, y]) => `${clamp(X(x), -2000, 2000).toFixed(1)} ${clamp(Y(y), -2000, 2000).toFixed(1)}`).join("L")}`} />
      </g>
      {tilt("clara", "a", "Clara's")}
      {tilt("hugo", "b", "Hugo's")}
      <Grip svg={svg} x={X(start[0])} y={Y(start[1])} now={start[0]} min={-2.6} max={2.6} says={`${dec(start[0])} and ${dec(start[1])}`} kind="b" label="The guess" move={(x, y) => put((x - CX) / S, (CY - y) / S)} nudge={(d, u) => (u ? put(start[0], start[1] + d / 20) : put(start[0] + d / 20, start[1]))} />
    </svg>
  );
}

const Rule = ({ f, one, other }: { f: number | null; one: boolean; other: boolean }) => {
  const g = f === null ? 0 : Math.abs(f);
  const more = Math.ceil(Math.log(1000) / -Math.log(g));
  const percent = g > 0.995 ? "more than 99.5" : dec(g * 100, g < 0.000995 ? 3 : g < 0.0995 ? 1 : 0);
  return (
    <>
      <p className="big">
        {one ? "The two lines are one." : f === null ? "One of them cannot answer." : g < 1e-9 ? "At most two rounds, and they are there." : even(g) ? "Round and round, and no nearer." : g < 1 ? `From the second round on, each round leaves ${percent.startsWith("more") ? "" : "about "}${percent}% of the error.` : `From the second round on, each round makes the error ${g < 1.01 ? "a little larger" : `${dec(g, g < 20 ? 2 : 0)} times as large`}.`}
      </p>
      <p>
        {one
          ? `Every point of it is a solution.${f === null ? "" : " The first round already ends at one of them, and there they stay."}`
          : f === null
            ? "The unknown that is asked for does not occur in that equation. Its line runs in the very direction in which the point should be moved."
            : g === 0
              ? "One of the equations contains only one of the unknowns, and that settles it."
              : even(g)
                ? "From the second round on, each round leads to the opposite side of the solution, just as far away. Only a guess with the right value at the beginning ends there at once."
                : g < 1
                  ? `Calculated with the exact factor, ${more} ${more === 1 ? "round" : "rounds"} after the first one ${more === 1 ? "makes" : "make"} the error at least a thousand times smaller, wherever the point begins.`
                  : "They walk away from the solution, unless the value they begin with happens to be exact. Let them exchange the unknowns."}
        {!one && f !== null && f < 0 && !even(g) && " In each of these rounds the error also changes its sign, so the way winds around the solution."}
      </p>
      <p className="lab">{other ? "Clara moves the point up or down to the green line, Hugo sideways to the other." : "Clara moves the point sideways to the green line, Hugo up or down to the other."}</p>
    </>
  );
};

function Lines() {
  const { clara, hugo, other } = own.use();
  const [start, setStart] = useState<Vec>([1.6, -1.8]);
  return (
    <>
      <p>Turn the two lines by their points, and put the first guess where you like. Or begin with</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.clara === clara && g.hugo === hugo)} on={(i) => own.set({ clara: GIVEN[i].clara, hugo: GIVEN[i].hugo, other: false })} label="A pair to begin with" />
      <div className="duo">
        <Field points={stairs(clara, hugo, start, 60, other)} start={start} move={setStart} />
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
          <Rule f={factor(clara, hugo, other)} one={clara === hugo} other={other} />
          <p className="hands__acts">
            <button type="button" className="drill__link" onClick={() => own.set({ other: !other })}>
              Let them exchange the unknowns
            </button>
          </p>
        </div>
      </div>
    </>
  );
}

/** The way of the point and the sizes of its error. `rule` says for which lines they were found. */
const BEGIN: { points: Vec[]; sizes: number[]; moved: boolean; rule?: string } = { points: [[1.6, -1.8]], sizes: [len([1.6, -1.8])], moved: false };
function Mistake() {
  const { clara, hugo, other } = own.use();
  const [last, setLast] = useState(BEGIN);
  const rule = [clara, hugo, other].join();
  // With other lines the point stays where it is, and its history begins again.
  const from = last.points[last.points.length - 1];
  const way = last === BEGIN || last.rule === rule ? last : { points: [from], sizes: [len(from)], moved: false };
  const setWay = (next: typeof BEGIN) => setLast({ ...next, rule });
  const f = factor(clara, hugo, other);
  const now = way.points[way.points.length - 1];
  const more = stairs(clara, hugo, now, 1, other).slice(1);
  const to = more.at(-1);
  /** Farther than this nobody can follow the point any more. */
  const lost = to !== undefined && len(to) >= 1e6;
  const outside = Math.abs(now[0]) > 2.6 || Math.abs(now[1]) > 2.2;
  const next = () => {
    if (to && !lost) setWay({ points: [...way.points, ...more].slice(-13), sizes: [...way.sizes, len(to)].slice(-9), moved: false });
  };
  const most = Math.max(...way.sizes, 1e-9);
  return (
    <>
      <p>These are your two lines from before. Let Clara and Hugo go round by round. Between two rounds, spoil their work: pull the point away.</p>
      <div className="duo">
        <Field points={way.points} start={[clamp(now[0], -2.6, 2.6), clamp(now[1], -2.2, 2.2)]} move={(v) => setWay({ points: [v], sizes: way.moved ? [...way.sizes.slice(0, -1), len(v)] : [...way.sizes, len(v)].slice(-9), moved: true })} />
        <div>
          <p className="hands__acts">
            <button type="button" className="drill__link" onClick={next} disabled={f === null || lost}>
              Next round
            </button>
            {outside && (
              <button type="button" className="drill__link" onClick={() => setWay(BEGIN)}>
                Begin again
              </button>
            )}
          </p>
          <svg viewBox="0 0 360 130" className="art art--square" role="img" aria-label="The size of the error in the last rounds">
            {/* If the lines are one, there is no single solution from which to measure. */}
            {(clara === hugo ? [] : way.sizes).map((s, i) => (
              <rect key={i} className="bar" x={i * 40} y={120 - (110 * s) / most} width={28} height={Math.max(1.5, (110 * s) / most)} />
            ))}
          </svg>
          <div className="duo__say" aria-live="polite" style={{ "--say": "7em" } as React.CSSProperties}>
            <p>
              {clara === hugo
                ? "The two lines are one, and every point of it is a solution. Turn one of them to see what becomes of a mistake."
                : f === null
                  ? "One of them cannot answer with these lines."
                  : way.moved
                    ? "A mistake, or a new guess: they cannot tell the difference. Go on."
                    : `The point is ${dec(len(now), 3)} away from the solution. ${outside ? `It has left the picture, and its handle waits at the edge. If the solution is (0, 0), the point is at (${dec(now[0], 1)}, ${dec(now[1], 1)}). ` : ""}${lost ? "The next round would lead more than a million away, so they stop here. " : ""}${even(f) ? "A mistake in the value with which a round begins changes sides in each round, and stays as large as it is." : Math.abs(f) < 1 ? "Whatever you did to it before is on its way out." : "A mistake in the value with which a round begins grows."}`}
            </p>
          </div>
        </div>
      </div>
    </>
  );
}

/** Clara and Hugo with the reader's own two equations: how they come to the solution or not (`lines`), and what becomes of a mistake (`mistake`). */
export default function TwoPeople({ show = "lines" }: { show?: "lines" | "mistake" }) {
  return show === "lines" ? <Lines /> : <Mistake />;
}
