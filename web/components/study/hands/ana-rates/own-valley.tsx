"use client";

import { useMemo, useRef } from "react";
import { Choose, Grip, Scrub, kept } from "../kit";
import { clamp, dec } from "../numbers";
import { CORNER, FLAT, THREAD, keepsTime, nears, period, shaped, stays, turn, type Valley } from "./valleys";
import "./rates.css";

/** A landscape of the reader's: its heights at −1 and at 1, and the second derivative at the bottom. */
interface Shape {
  left: number;
  right: number;
  bend: number;
}
const made = ({ left, right, bend }: Shape) => shaped(bend, (right - left) / 2, (right + left - bend) / 2);
const GIVEN: { name: string; valley?: Valley; shape: Shape; late?: true }[] = [
  { name: "keys on a thread", valley: THREAD, shape: { left: 0.46, right: 0.46, bend: 1 } },
  { name: "lopsided", shape: { left: 0.3, right: 0.8, bend: 1 } },
  { name: "steeper outside", shape: { left: 0.8, right: 0.8, bend: 1 } },
  { name: "x⁴ : 4", valley: FLAT, shape: { left: 0.25, right: 0.25, bend: 0.2 }, late: true },
  { name: "a corner, |x|", valley: CORNER, shape: { left: 1, right: 1, bend: 1 }, late: true },
];
/** At most two decimals, and none that are 0. */
const short = (v: number) => dec(v, 2).replace(/\.?0+$/, "");
const own = kept<Shape & { given: number; h: number }>({ ...GIVEN[1].shape, given: 1, h: 1 });

const [CX, U, FLOOR, TALL] = [230, 105, 268, 120];
const X = (x: number) => CX + x * U;
const Y = (v: number) => FLOOR - v * TALL;
const FAR = 1.8;
/** The second drawing: how far out to the right, the time of a swing upwards. */
const [LONG, BOTTOM] = [14, 280];
const H = (h: number) => 46 + (h / FAR) * 380;
const S = (t: number) => BOTTOM - (t / LONG) * 250;

/** The reader's own valley beside the spring at its bottom (`spring`), and later the times of all its swings (`times`). */
export default function OwnValley({ show = "spring" }: { show?: "spring" | "times" }) {
  const { given, h, left, right, bend } = own.use();
  const svg = useRef<SVGSVGElement>(null);
  const valley = useMemo(() => GIVEN[given]?.valley ?? made({ left, right, bend }), [given, left, right, bend]);
  const good = useMemo(() => keepsTime(valley, 0.01, FAR), [valley]);
  const all = useMemo(() => Array.from({ length: 60 }, (_, i) => ((i + 1) * FAR) / 60).map((a) => [a, period(valley, a)] as const), [valley]);
  const T = valley.bend ? (2 * Math.PI) / Math.sqrt(valley.bend) : null;
  const t = period(valley, h);
  const b = turn(valley, h);
  const still = stays(valley, h);
  const goal = nears(valley, h);
  const shape = (s: Partial<Shape>) => own.set({ left, right, bend, ...s, given: -1 });
  const far = (v: number) => own.set({ h: clamp(Math.round(v * 20) / 20, 0.05, FAR) });
  const side = (one: "left" | "right", v: number) => shape({ [one]: clamp(Math.round(v * 20) / 20, 0.1, 1.8) });
  const ground = Array.from({ length: 161 }, (_, i) => -2 + i / 40).map((x) => [x, valley.v(x)]);
  /** Pieces of a curve that stay in the picture. */
  const line = (points: (readonly [number, number])[], ok: (p: readonly [number, number]) => boolean) => {
    let d = "";
    let pen = false;
    for (const q of points) {
      if (ok(q)) d += `${pen ? "L" : "M"}${q[0].toFixed(1)} ${q[1].toFixed(1)}`;
      pen = ok(q);
    }
    return d;
  };
  const inside = (p: readonly [number, number]) => p[1] > 8 && p[1] < 306;
  const offered = GIVEN.map((g, i) => ({ ...g, i })).filter((g) => show === "times" || !g.late);
  const part = T && t ? (t / T - 1) * 100 : 0;
  const compare = !T ? "" : Math.abs(part) < 0.05 ? "as long as the spring, as far as one can see here" : `${dec(Math.abs(part), 1)} percent ${part > 0 ? "longer" : "shorter"} than the spring`;
  const times = all.map(([a, p]) => [H(a), p === null ? NaN : S(p)] as const);
  return (
    <>
      <p>
        {show === "spring"
          ? "Shape a valley with the two green points, and choose with the other one how far out the thing is let go. The dashed line is the spring at the bottom."
          : "This is still your valley. The second picture shows the time of a swing for sixty distances up to 1.8, joined by a line. The narrow swings stand on the left. Where the line leaves the picture at the top, a swing takes longer than 14. Where it is missing, the thing does not swing to and fro about 0."}
      </p>
      <Choose names={offered.map((g) => g.name)} at={offered.findIndex((g) => g.i === given)} on={(k) => own.set({ ...offered[k].shape, given: offered[k].i })} label="A valley to begin with" />
      <div className={show === "times" ? "duo duo--even" : "duo"}>
        <svg ref={svg} viewBox="0 0 460 320" className="art art--square" role="group" aria-label="A valley with a local minimum at 0, and the place where the thing is let go">
          {valley.bend ? <path className="beside beside--broken" d={line(ground.map(([x]) => [X(x), Y((valley.bend! * x * x) / 2)] as const), inside)} /> : null}
          <path className="law" d={line(ground.map(([x, v]) => [X(x), Y(v)] as const), inside)} />
          {b !== null && <path className="guide" d={`M${X(b).toFixed(1)} ${Y(valley.v(h)).toFixed(1)}H${X(h).toFixed(1)}`} />}
          {b !== null && <circle cx={X(b).toFixed(1)} cy={Y(valley.v(b)).toFixed(1)} r={5} className="weight" />}
          <path className="guide" d={`M${X(h).toFixed(1)} ${clamp(Y(valley.v(h)), 8, 300).toFixed(1)}V300`} />
          <Grip svg={svg} x={X(-1)} y={Y(valley.v(-1))} now={left} min={0.1} max={1.8} kind="a" label="The height of the valley on the left" move={(_, y) => side("left", (FLOOR - y) / TALL)} nudge={(d) => side("left", valley.v(-1) + d / 20)} />
          <Grip svg={svg} x={X(1)} y={Y(valley.v(1))} now={right} min={0.1} max={1.8} kind="a" label="The height of the valley on the right" move={(_, y) => side("right", (FLOOR - y) / TALL)} nudge={(d) => side("right", valley.v(1) + d / 20)} />
          <Grip svg={svg} x={X(h)} y={300} now={h} min={0.05} max={FAR} kind="b" label="How far out the thing is let go" move={(x) => far((x - CX) / U)} nudge={(d) => far(h + d / 20)} />
        </svg>
        {show === "times" && (
          <svg viewBox="0 0 460 320" className="art art--square" role="img" aria-label={`The time of a swing for sixty distances at which the thing is let go. ${t === null ? `At ${short(h)} there is no swing.` : t > LONG ? `At ${short(h)} the time ${dec(t)} lies above the picture.` : ""}`}>
            <path className="axis" d={`M${H(0)} 20V${BOTTOM}H436`} />
            {[0, 5, 10].map((s) => (
              <text key={s} x={24} y={S(s) + 6}>
                {s}
              </text>
            ))}
            {[0.5, 1, 1.5].map((a) => (
              <text key={a} x={H(a)} y={BOTTOM + 26}>
                {dec(a, 1)}
              </text>
            ))}
            {T && T < LONG && <path className="beside beside--broken" d={`M${H(0)} ${S(T).toFixed(1)}H436`} />}
            <svg x={0} y={10} width={460} height={300} viewBox="0 10 460 300" overflow="hidden">
              <path className="law" d={line(times, (q) => !Number.isNaN(q[1]))} />
            </svg>
            {t !== null && t > LONG && (
              <>
                <path className="hop hop-b" d={`M${H(h).toFixed(1)} 62V34m-7 9l7 -9l7 9`} />
                <text x={clamp(H(h), 70, 420)} y={86}>
                  {dec(t)}
                </text>
              </>
            )}
            {t !== null && t <= LONG && <circle cx={H(h).toFixed(1)} cy={S(t).toFixed(1)} r={7} className="dot-b" />}
          </svg>
        )}
        <div className="duo__say" aria-live="polite" style={{ "--say": show === "spring" ? "15em" : "10em", gridColumn: show === "times" ? "1 / -1" : undefined } as React.CSSProperties}>
          {!GIVEN[given]?.valley && (
            <p>
              The second derivative at the bottom is <Scrub value={bend} min={0.2} max={3} step={0.1} label="The second derivative at the bottom" show={(v) => dec(v, 1)} on={(v) => shape({ bend: Math.round(v * 10) / 10 })} />.
            </p>
          )}
          <p className="big">{t === null ? `Let go at ${short(h)}, ${still ? "it stays there. The valley is level at this place." : goal !== null ? `it comes nearer and nearer to ${dec(goal)}, and never arrives.` : "it does not swing to and fro about 0."}` : `Let go at ${short(h)}, it takes the time ${dec(t)} for one swing.`}</p>
          {T ? (
            <p>
              {t !== null && `That is ${compare}, which takes ${dec(T)}. `}
              {good === null || good < 0.01
                ? "Even at the distance 0.01 it is out by more than one percent. The theorem still promises that narrower swings come as near as you like."
                : good >= FAR - 1e-9
                  ? "In the whole picture no swing is out by more than one percent."
                  : `Up to the distance ${dec(good)} no swing is out by more than one percent, calculated for each hundredth.`}
            </p>
          ) : (
            <p>
              {valley.bend === 0
                ? `There is no spring at the bottom, since the second derivative there is 0. Half as far out it would take ${dec(period(valley, h / 2)!)}, twice as long.`
                : `At the corner there is no second derivative, and no spring. A quarter as far out it would take ${dec(period(valley, h / 4)!)}, half as long.`}{" "}
              The theorem says nothing here.
            </p>
          )}
        </div>
      </div>
    </>
  );
}
