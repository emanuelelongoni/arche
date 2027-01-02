"use client";

import { useMemo, useRef } from "react";
import { Choose, Grip, Scrub, kept } from "../kit";
import { clamp, dec } from "../numbers";
import { CORNER, FLAT, THREAD, course, endless, keepsTime, period, shaped, type Valley } from "./valleys";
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
/** A place in words, with "about" if two decimals do not give it exactly. */
const near = (v: number) => (Math.abs(v * 100 - Math.round(v * 100)) < 1e-6 ? short(v) : `about ${dec(v)}`);
/** Two decimals, or as many more as it takes to tell a number from the limit of the picture that it passes. */
function apart(v: number, limit: number) {
  let digits = 2;
  while (digits < 6 && Math.abs(Number(v.toFixed(digits)) - limit) < 1e-9) digits++;
  return dec(v, digits);
}
const timed = (t: number) => apart(t, LONG);
/** A distance and the time of its swing, or null if there is none. */
type Timed = readonly [a: number, time: number | null];
const SAMPLES = 180;
/** For a drawn line fewer points of each integral are enough, so that it follows the hand. */
const DRAWN = 600;
/** Where the time changes much from one distance to the next, those between them are calculated too. */
function finer(valley: Valley, piece: Timed[], deep = 6): Timed[] {
  const out: Timed[] = piece.slice(0, 1);
  for (let i = 1; i < piece.length; i++) {
    const [[a, s], [b, t]] = [piece[i - 1], piece[i]];
    if (deep > 0 && s !== null && t !== null && Math.abs(s - t) > 0.4 && Math.min(s, t) < LONG) {
      const m = (a + b) / 2;
      out.push(...finer(valley, [piece[i - 1], [m, period(valley, m, DRAWN)], piece[i]], deep - 1).slice(1));
    } else out.push(piece[i]);
  }
  return out;
}
const own = kept<Shape & { given: number; h: number }>({ ...GIVEN[1].shape, given: 1, h: 1 });

/** The left end of the drawn landscape is −2, up to rounding. */
const EDGE = -2 - 1e-6;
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
  /** Where the time grows beyond every bound the curve is cut, and led close to that distance from both sides. */
  const cuts = useMemo(() => endless(valley, FAR), [valley]);
  const pieces = useMemo(() => {
    if (show === "spring") return [];
    const close = cuts.flatMap((c) => [3e-3, 1e-3, 1e-4, 1e-5, 1e-6].flatMap((e) => [c - e, c + e])).filter((a) => a > 0 && a <= FAR);
    const all = [...Array.from({ length: SAMPLES }, (_, i) => ((i + 1) * FAR) / SAMPLES), ...close].filter((a) => cuts.every((c) => Math.abs(a - c) > 5e-7)).sort((x, y) => x - y);
    const timed = all.map((a): Timed => [a, period(valley, a, DRAWN)]);
    return [0, ...cuts].map((c, i) => finer(valley, timed.filter(([a]) => a > c && a < (cuts[i] ?? Infinity))));
  }, [valley, cuts, show]);
  const T = valley.bend ? (2 * Math.PI) / Math.sqrt(valley.bend) : null;
  const t = period(valley, h);
  const goes = course(valley, h);
  const b = goes.kind === "swings" ? goes.turn : null;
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
  const times = pieces.map((piece) => piece.map(([a, p]) => [H(a), p === null ? NaN : S(p)] as const));
  return (
    <>
      <p>
        {show === "spring"
          ? `Shape a valley with the two green points, and choose with the other one how far out the thing is let go. ${valley.bend ? "The dashed line is the spring at the bottom." : "There is no spring at the bottom of this one."}`
          : "This is still your valley. The second picture shows the time of a swing for distances from 0.01 to 1.8. The narrow swings stand on the left. The curve joins calculated times, so it can miss a very narrow peak. At a dotted upright line the time grows beyond every bound. At a calculated distance without a point of the curve, a swing takes longer than 14, or there is no swing about 0. For the distance you choose, the picture says which."}
      </p>
      <Choose names={offered.map((g) => g.name)} at={offered.findIndex((g) => g.i === given)} on={(k) => own.set({ ...offered[k].shape, given: offered[k].i })} label="A valley to begin with" />
      <div className={show === "times" ? "duo duo--even" : "duo"}>
        <svg ref={svg} viewBox="0 0 460 320" className="art art--square" role="group" aria-label="A valley with a local minimum at 0, and the place where the thing is let go">
          {/* High up the marks would lie over what stands above the drawing. */}
          <svg x={0} y={0} width={460} height={320} viewBox="0 0 460 320" overflow="hidden">
            {valley.bend ? <path className="beside beside--broken" d={line(ground.map(([x]) => [X(x), Y((valley.bend! * x * x) / 2)] as const), inside)} /> : null}
            <path className="law" d={line(ground.map(([x, v]) => [X(x), Y(v)] as const), inside)} />
            {b !== null && <path className="guide" d={`M${X(Math.max(b, -2.1)).toFixed(1)} ${Y(valley.v(h)).toFixed(1)}H${X(h).toFixed(1)}`} />}
            {b !== null && b >= EDGE && <circle cx={X(b).toFixed(1)} cy={Y(valley.v(b)).toFixed(1)} r={5} className="weight" />}
            <path className="guide" d={`M${X(h).toFixed(1)} ${clamp(Y(valley.v(h)), 8, 300).toFixed(1)}V300`} />
            {Y(valley.v(h)) < 8 && <path className="hop hop-b" d={`M${X(h).toFixed(1)} 36V10m-7 9l7 -9l7 9`} />}
          </svg>
          <Grip svg={svg} x={X(-1)} y={Y(valley.v(-1))} now={left} min={0.1} max={1.8} kind="a" label="The height of the valley on the left" move={(_, y) => side("left", (FLOOR - y) / TALL)} nudge={(d) => side("left", valley.v(-1) + d / 20)} />
          <Grip svg={svg} x={X(1)} y={Y(valley.v(1))} now={right} min={0.1} max={1.8} kind="a" label="The height of the valley on the right" move={(_, y) => side("right", (FLOOR - y) / TALL)} nudge={(d) => side("right", valley.v(1) + d / 20)} />
          <Grip svg={svg} x={X(h)} y={300} now={h} min={0.05} max={FAR} kind="b" label="How far out the thing is let go" move={(x) => far((x - CX) / U)} nudge={(d) => far(h + d / 20)} />
        </svg>
        {show === "times" && (
          <svg viewBox="0 0 460 320" className="art art--square" role="img" aria-label={`The time of a swing for the distances from 0.01 to 1.8. ${t === null ? `At ${short(h)} there is no swing about 0.` : t > LONG ? `At ${short(h)} the time, ${timed(t)}, lies above the picture.` : ""}`}>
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
            <svg x={0} y={S(LONG)} width={460} height={290} viewBox={`0 ${S(LONG)} 460 290`} overflow="hidden">
              <path className="law" d={times.map((piece) => line(piece, (q) => !Number.isNaN(q[1]))).join("")} />
            </svg>
            {cuts.map((c) => (
              <path key={c} className="guide" d={`M${H(c).toFixed(1)} ${S(LONG)}V${BOTTOM}`} />
            ))}
            {t === null && (
              <text x={clamp(H(h), 110, 380)} y={BOTTOM - 12}>
                no swing about 0
              </text>
            )}
            {t !== null && t > LONG && (
              <>
                <path className="hop hop-b" d={`M${H(h).toFixed(1)} 62V34m-7 9l7 -9l7 9`} />
                <text x={clamp(H(h), 70, 420)} y={86}>
                  {timed(t)}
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
          <p className="big">{t === null ? `Let go at ${short(h)}, ${goes.kind === "stays" ? "it stays there. The valley is level at this place." : goes.kind === "nears" ? `it comes nearer and nearer to ${near(goes.place)}, and never arrives.` : "it does not swing to and fro about 0."}` : `Let go at ${short(h)}, it takes the time ${timed(t)} for one swing.`}</p>
          {T ? (
            <p>
              {t !== null && `That is ${compare}, which takes ${dec(T)}. `}
              {b !== null && b < EDGE && `On the other side it goes as far as ${apart(b, -2)}, beyond the picture. `}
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
