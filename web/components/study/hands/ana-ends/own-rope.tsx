"use client";

import { useMemo, useRef, useState } from "react";
import { Choose, kept } from "../kit";
import { dec } from "../numbers";
import { One, Pull, Say, back, graph, scale, through } from "./draw";
import { STEPS, angles, rope, shot, tones } from "./rope";

const GIVEN = [
  { name: "a weak place", knots: [1.4, 1.2, 0.2, 1, 1.4] },
  { name: "the hanging rope", knots: [0, 0.25, 0.5, 0.75, 1].map((x) => 1 / 7 + x) },
  { name: "an even string", knots: [1, 1, 1, 1, 1] },
  { name: "nearly slack at one end", knots: [0.1, 0.1, 0.3, 1, 2] },
];
/** The reader's own rope: the pull at five places. */
const own = kept({ knots: GIVEN[0].knots });
const [W, L, R] = [600, 30, 570];
const X = scale(0, 1, L, R);
const PX = back(0, 1, L, R);
const FLOOR = 122;
const P = scale(0, 2, FLOOR, 24);
const PULL = back(0, 2, FLOOR, 24);
const PLACES = ["at the left end", "at a quarter", "in the middle", "at three quarters", "at the right end"];

/** The pull along the rope, with five points to draw it by. */
function Strip({ svg, p, knots }: { svg: React.RefObject<SVGSVGElement | null>; p: (x: number) => number; knots: number[] }) {
  return (
    <>
      <path className="pl-area" d={`${graph(p, 0, 1, X, P)}L${R} ${FLOOR}L${L} ${FLOOR}Z`} />
      <text x={L} y={12} data-start="">
        the pull
      </text>
      {knots.map((v, i) => (
        <One key={i} svg={svg} along="y" x={X(i / 4)} y={P(v)} v={v} lo={0.1} hi={2} step={0.05} to={PULL} kind="a" label={`The pull ${PLACES[i]}`} on={(to) => own.set({ knots: knots.map((k, j) => (j === i ? to : k)) })} />
      ))}
    </>
  );
}

function Push({ svg, r, knots }: Part) {
  const [{ s, x }, put] = useState({ s: 0.2, x: 0.7 });
  const [one, two] = [(y: number) => r.green(y, s), (y: number) => r.green(y, x)];
  const top = Math.max(one(s), two(x));
  const Y = scale(0, top, 176, 300);
  const [there, here] = [r.green(x, s), r.green(s, s)];
  const other = r.green(x, x);
  return {
    tall: 320,
    says: `Pushed at ${dec(s)} the rope gives way by ${dec(there, 3)} at ${dec(x)}, and the other way round`,
    drawing: (
      <>
        <Strip svg={svg} p={r.p} knots={knots} />
        <path className="axis" d={`M${L} 176H${R}`} />
        <path className="pl-a" d={graph(one, 0, 1, X, Y, 200)} />
        <path className="pl-b" d={graph(two, 0, 1, X, Y, 200)} />
        <path className="guide" d={`M${X(x).toFixed(1)} 176V${Y(there).toFixed(1)}M${X(s).toFixed(1)} 176V${Y(there).toFixed(1)}M${X(s).toFixed(1)} ${Y(there).toFixed(1)}H${X(x).toFixed(1)}`} />
        <One svg={svg} along="x" x={X(s)} y={176} v={s} lo={0.02} hi={0.98} step={0.01} to={PX} kind="a" label="The first place" on={(v) => put({ s: v, x })} />
        <One svg={svg} along="x" x={X(x)} y={176} v={x} lo={0.02} hi={0.98} step={0.01} to={PX} kind="b" label="The second place" on={(v) => put({ s, x: v })} />
      </>
    ),
    words: (
      <>
        <p className="big">{s === x ? `Both places are the same. It gives way by ${dec(there, 3)}.` : `Both times it is ${dec(there, 3)}.`}</p>
        {s !== x && (
          <>
            <p>
              Push at {dec(s)} and measure at {dec(x)}, the green shape. Push at {dec(x)} and measure at {dec(s)}, the brown one.
            </p>
            <p>
              But the pushed places themselves give way by {dec(here, 3)} and {dec(other, 3)}.
            </p>
          </>
        )}
      </>
    ),
  };
}

function Angle({ svg, r, knots, first }: Part) {
  const [raw, put] = useState<number | null>(null);
  const top = Math.ceil(first[3] * 1.12);
  const lambda = Math.min(raw ?? first[0] * 2.2, top);
  const [turned, points] = [angles(r.p, lambda), shot(r.p, lambda)];
  const half = turned[STEPS] / Math.PI;
  const hit = first.findIndex((l) => Math.abs(l - lambda) < 1e-6 * l) + 1;
  const still = hit ? hit - 1 : Math.ceil(half) - 1;
  const high = Math.max(...points.map(([, u]) => Math.abs(u)));
  const wide = Math.max(...points.map(([m]) => Math.abs(m)));
  const U = scale(-high, high, 304, 176);
  const next = first.slice(0, 4).find((l) => l > lambda * (1 + 1e-6));
  const path = points.filter((_, i) => i % 2 === 0).map(([m, u]): [number, number] => [230 + (m / wide) * 165, 170 - (u / high) * 140]);
  return {
    tall: 320,
    says: `A shot with λ = ${dec(lambda, 1)} and ${still} still points`,
    drawing: (
      <>
        <Strip svg={svg} p={r.p} knots={knots} />
        <path className="axis" d={`M${L} 240H${R}`} />
        <path className="pl-a" d={through(points.map(([, u], i) => [X(i / STEPS), U(u)]))} />
        <circle cx={R} cy={Number(U(points[STEPS][1]).toFixed(1))} r={8} className={hit ? "found" : "dot-b"} />
      </>
    ),
    beside: (
      <svg viewBox="0 0 460 330" className="art art--square" role="img" aria-label={`The point (pu′, u) makes ${dec(half)} half turns`}>
        <path className="axis" d="M20 170H440M230 14V326" />
        <path className="pl-a" d={through(path)} />
        <circle cx={path[0][0].toFixed(1)} cy={path[0][1].toFixed(1)} r={5} className="dot-a" />
        <circle cx={path.at(-1)![0].toFixed(1)} cy={path.at(-1)![1].toFixed(1)} r={8} className={hit ? "found" : "dot-b"} />
        <text x={434} y={160} data-end="" className="sym">
          pu′
        </text>
        <text x={240} y={24} data-start="" className="sym">
          u
        </text>
      </svg>
    ),
    under: (
      <>
        <Pull name="The number λ" says={`λ = ${dec(lambda, 2)}`} value={lambda} min={0} max={top} step={top / 1000} on={put} />
        <p className="hands__acts">
          <button type="button" className="drill__link" onClick={() => put(next ?? first[0])}>
            {next ? "Go up to the next tone" : "Go to the first tone"}
          </button>
        </p>
      </>
    ),
    words: (
      <>
        <p className="big">
          {hit ? `It arrives at 0. This is your tone number ${hit}.` : `${dec(half)} half turns, and the shot misses.`}
        </p>
        <p>
          {hit
            ? `The angle has made ${hit === 1 ? "one half turn" : `${hit} half turns`}, so there ${still === 1 ? "is one still point" : `are ${still || "no"} still points`} on the way, and ${hit === 1 ? "one belly" : `${hit} bellies`}.`
            : still
              ? `It has passed ${still === 1 ? "one multiple" : `${still} multiples`} of π, and so the shape has ${still === 1 ? "one still point" : `${still} still points`} on the way.`
              : "It has not yet reached π, and so the shape has no still point on the way."}
        </p>
      </>
    ),
  };
}

function Tones({ svg, r, knots, first }: Part) {
  const root = first.map((l, i) => Math.sqrt(l) / (i + 1));
  const limit = Math.PI / r.time;
  const far = Math.max(...root.map((v) => Math.abs(v - limit)), limit * 0.05) * 1.15;
  const Y = scale(limit - far, limit + far, 306, 180);
  const off = (i: number) => (root[i] / limit - 1) * 100;
  const than = (i: number) => (Math.abs(off(i)) < 0.05 ? "hits it" : `is ${dec(Math.abs(off(i)), 1)} per cent ${off(i) < 0 ? "below" : "above"} it`);
  return {
    tall: 320,
    says: "The first tones, each divided by its number",
    drawing: (
      <>
        <Strip svg={svg} p={r.p} knots={knots} />
        <path className="goal" strokeDasharray="7 6" d={`M${L} 243H${R}`} />
        {root.map((v, i) => (
          <g key={i}>
            <path className="guide" d={`M${(X((i + 0.6) / 6.2)).toFixed(1)} 243V${Y(v).toFixed(1)}`} />
            <circle cx={X((i + 0.6) / 6.2).toFixed(1)} cy={Y(v).toFixed(1)} r={8} className="dot-a" />
            <text x={X((i + 0.6) / 6.2).toFixed(1)} y={338}>
              {i + 1}
            </text>
          </g>
        ))}
      </>
    ),
    words: (
      <>
        <p className="big">Your frequencies are as 1 : {[1, 2, 3].map((i) => dec(Math.sqrt(first[i] / first[0]))).join(" : ")}.</p>
        <p>
          A short wave needs the time <i>τ</i> = {dec(r.time, 3)} from end to end, and π/<i>τ</i> is {dec(limit, 3)}, the broken line. The first tone {than(0)}. The sixth, divided by 6, {than(5)}.
        </p>
      </>
    ),
  };
}

function Diagonal({ svg, r, knots, first }: Part) {
  const give = (x: number) => r.green(x, x);
  const top = Math.max(...Array.from({ length: 101 }, (_, i) => give(i / 100)));
  const Y = scale(0, top, 270, 160);
  const shares = first.slice(0, 4).map((l) => 1 / l);
  const known = shares.reduce((a, b) => a + b, 0);
  // Rounded down, with room for the error of the area, so that it stays a bound.
  const least = Math.floor(100 / (r.area + 1e-5)) / 100;
  let at = L;
  return {
    tall: 330,
    says: `How far each place gives way to its own push. The area is about ${dec(r.area, 3)}`,
    drawing: (
      <>
        <Strip svg={svg} p={r.p} knots={knots} />
        <path className="pl-area" d={`${graph(give, 0, 1, X, Y, 200)}L${R} 270L${L} 270Z`} />
        <path className="pl-a" d={graph(give, 0, 1, X, Y, 200)} />
        {[...shares, r.area - known].map((v, i) => {
          const wide = (v / r.area) * (R - L);
          const from = at;
          at += wide;
          return <rect key={i} x={from.toFixed(1)} y={296} width={Math.max(0, wide - 3).toFixed(1)} height={24} className={i < 4 ? "bar" : "pl-faint"} />;
        })}
      </>
    ),
    words: (
      <>
        <p className="big">The area is about {dec(r.area, 3)}, and so is the sum over all your tones.</p>
        <p>
          The first four give about {shares.map((v) => dec(v, 3)).join(", ")}, and together about {dec(known, 3)}. All the others together have what remains, about {dec(r.area - known, 3)}, the pale piece of the bar. For this one need not calculate any of them.
        </p>
        <p>
          The area alone says that <i>λ</i>₁ is greater than {dec(least)}. It is about {dec(first[0])}.
        </p>
      </>
    ),
  };
}

type Part = { svg: React.RefObject<SVGSVGElement | null>; r: ReturnType<typeof rope>; knots: number[]; first: number[] };
type Shown = { tall: number; says: string; drawing: React.ReactNode; beside?: React.ReactNode; under?: React.ReactNode; words: React.ReactNode };
const LEAD = {
  push: "Draw a rope of your own: the five points say how strong the pull is along it. Then move the two places below.",
  angle: "Draw a rope of your own: the five points say how strong the pull is along it. Then shoot from the left end, and let λ grow.",
  tones: "The same rope once more. You may change it here as well.",
  diagonal: "Draw a rope of your own: the five points say how strong the pull is along it. Below them stands how far each place gives way when one pushes just there.",
};
const PART: Record<"push" | "angle" | "tones" | "diagonal", (part: Part) => Shown> = { push: Push, angle: Angle, tones: Tones, diagonal: Diagonal };

/** The reader's own uneven rope, held at both ends. Two places that change their parts (`push`), a shot and its angle (`angle`), high tones (`tones`), the sum over all tones (`diagonal`). */
export default function OwnRope({ show = "push" }: { show?: keyof typeof PART }) {
  const { knots } = own.use();
  const svg = useRef<SVGSVGElement>(null);
  const r = useMemo(() => rope(knots), [knots]);
  const first = useMemo(() => (show === "push" ? [] : tones(r.p, 6)), [r, show]);
  const usePart = PART[show]; // each part keeps what the reader has moved in it
  const at = usePart({ svg, r, knots, first });
  return (
    <>
      <p>{LEAD[show]}</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.knots.join() === knots.join())} on={(i) => own.set({ knots: GIVEN[i].knots })} label="A rope to begin with" />
      <div className={at.beside ? "duo duo--even" : "duo"}>
        <svg ref={svg} viewBox={`0 0 ${W} ${show === "tones" ? 344 : at.tall}`} className="art" role="group" aria-label={at.says}>
          {at.drawing}
        </svg>
        {at.beside ?? <Say tall="13em">{at.words}</Say>}
      </div>
      {at.under}
      {at.beside && <Say tall="5.5em">{at.words}</Say>}
    </>
  );
}
