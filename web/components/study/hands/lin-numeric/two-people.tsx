"use client";

import { useRef, useState } from "react";
import { Choose, Grip, kept } from "../kit";
import { clamp, dec } from "../numbers";
import { unit, type Vec } from "../lin-svd/plane";
import { factor, len, stairs } from "./calc";

const GIVEN = [
  { name: "The first pair", clara: 104, hugo: 162, other: false },
  { name: "Nearly parallel", clara: 137, hugo: 133, other: false },
  { name: "At right angles", clara: 120, hugo: 30, other: false },
];
/** The two lines of the reader, through the solution, and who solves for which unknown. */
const own = kept({ clara: 104, hugo: 162, other: false });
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
    return <Grip svg={svg} x={X(r * x)} y={Y(r * y)} now={v} says={`${v} degrees`} kind={kind} label={`Turn ${name} line`} move={(px, py) => set((Math.atan2(CY - py, px - CX) * 180) / Math.PI)} nudge={(d) => set(v + d)} />;
  };
  return (
    <svg ref={svg} viewBox={`0 0 ${W} 400`} className="art art--square" role="img" aria-label="Two lines that cross in the solution, and the way of the point">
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
      <Grip svg={svg} x={X(start[0])} y={Y(start[1])} now={start[0]} says={`${dec(start[0])} and ${dec(start[1])}`} kind="b" label="The guess" move={(x, y) => put((x - CX) / S, (CY - y) / S)} nudge={(d, u) => (u ? put(start[0], start[1] + d / 20) : put(start[0] + d / 20, start[1]))} />
    </svg>
  );
}

const Rule = ({ f, other }: { f: number | null; other: boolean }) => {
  const g = f === null ? 0 : Math.abs(f);
  return (
    <>
      <p className="big">
        {f === null ? "One of them cannot answer." : g < 5e-4 ? "Two answers, and they are there." : Math.abs(g - 1) < 5e-4 ? "Round and round, for ever." : g < 1 ? `Each round leaves ${g > 0.995 ? "more than 99.5" : dec(g * 100, g < 0.0995 ? 1 : 0)}% of the error.` : `Each round makes the error ${dec(g, g < 20 ? 2 : 0)} times as large.`}
      </p>
      <p>
        {f === null
          ? "The unknown that is asked for does not occur in that equation. Its line runs in the very direction in which the point should be moved."
          : g < 5e-4
            ? "One of the equations contains only one of the unknowns, and that settles it."
            : Math.abs(g - 1) < 5e-4
              ? "The two lines are equally steep, in the sense that matters here. The error keeps its size."
              : g < 1
                ? `So ${Math.ceil(Math.log(1000) / -Math.log(g))} ${g <= 0.001 ? "round makes" : "rounds make"} it a thousand times smaller. Where the point begins does not matter.`
                : "The solution is there, and they walk away from it. Let them exchange the unknowns."}
        {f !== null && f < 0 && g >= 5e-4 && " The error changes its sign in each round, so the way winds around the solution."}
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
          <Rule f={factor(clara, hugo, other)} other={other} />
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

function Mistake() {
  const { clara, hugo, other } = own.use();
  const [way, setWay] = useState<{ points: Vec[]; sizes: number[]; moved: boolean }>({ points: [[1.6, -1.8]], sizes: [len([1.6, -1.8])], moved: false });
  const f = factor(clara, hugo, other);
  const now = way.points[way.points.length - 1];
  const next = () => {
    const more = stairs(clara, hugo, now, 1, other).slice(1);
    const to = more.at(-1);
    if (to && len(to) < 1e6) setWay({ points: [...way.points, ...more].slice(-13), sizes: [...way.sizes, len(to)].slice(-9), moved: false });
  };
  const most = Math.max(...way.sizes, 1e-9);
  return (
    <>
      <p>These are your two lines from before. Let Clara and Hugo go round by round. Between two rounds, spoil their work: pull the point away.</p>
      <div className="duo">
        <Field points={way.points} start={[clamp(now[0], -2.6, 2.6), clamp(now[1], -2.2, 2.2)]} move={(v) => setWay({ points: [v], sizes: way.moved ? [...way.sizes.slice(0, -1), len(v)] : [...way.sizes, len(v)].slice(-9), moved: true })} />
        <div>
          <p className="hands__acts">
            <button type="button" className="drill__link" onClick={next} disabled={f === null}>
              Next round
            </button>
          </p>
          <svg viewBox="0 0 360 130" className="art art--square" role="img" aria-label="The size of the error in the last rounds">
            {way.sizes.map((s, i) => (
              <rect key={i} className="bar" x={i * 40} y={120 - (110 * s) / most} width={28} height={Math.max(1.5, (110 * s) / most)} />
            ))}
          </svg>
          <div className="duo__say" aria-live="polite" style={{ "--say": "7em" } as React.CSSProperties}>
            <p>
              {way.moved ? "A mistake, or a new guess: they cannot tell the difference. Go on." : `The point is ${dec(len(now), 3)} away from the solution. ${f === null ? "One of them cannot answer." : Math.abs(f) < 1 ? "Whatever you did to it before is on its way out." : "With these lines nothing is ever forgotten, and it need not be a mistake that grows."}`}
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
