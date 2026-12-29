"use client";

import { useRef } from "react";
import { frame, type Vec } from "../contours";
import { Choose, Grip, kept } from "../kit";
import { clamp, dec } from "../numbers";
import { comes, corrections, elbow, hand, MANY, off, reachable, turnFor } from "./arm-angles";
import "./maps.css";

const RAD = Math.PI / 180;
const BEGIN = [
  { name: "at a right angle", bend: 90 },
  { name: "nearly stretched", bend: 25 },
  { name: "nearly folded", bend: 150 },
  { name: "stretched", bend: 0 },
];
/** The reader's arm: the bend at the beginning (the upper arm points to the right), the place that is asked for, and how many corrections are made. In the second part, the bend that the reader looks at. */
const own = kept({ bend: 90, to: [1.2, 1.1] as Vec, n: 1, look: 90 });
const MM = 250;
const { X, Y, P, back } = frame({ x: [-2.25, 2.25], y: [-2.25, 2.25] }, 450, 450, 5, 5);
const U = 100;
/** Millimetres: more places for less, and a bound where two places would say 0. */
const mm = (v: number) => (v * MM < 0.005 ? "less than 0.01" : dec(v * MM, v * MM >= 9.95 ? 0 : v * MM >= 0.95 ? 1 : 2));
const Reach = () => (
  <>
    <circle className="reach" cx={X(0)} cy={Y(0)} r={2 * U} />
    <circle className="spot" cx={X(0)} cy={Y(0)} r={6} />
    <text x={X(0)} y={Y(0) + 27}>
      shoulder
    </text>
  </>
);
const Limbs = ({ at, pale }: { at: Vec; pale?: boolean }) => <path className={`limb${pale ? " limb--pale" : ""}`} d={`M${P([0, 0])}L${P(elbow(at))}L${P(hand(at))}`} />;

function Correct() {
  const { bend, to, n } = own.use();
  const svg = useRef<SVGSVGElement>(null);
  const from: Vec = [0, bend * RAD];
  const all = corrections(from, to, n);
  const now = all.at(-1);
  const far = Math.hypot(...to) > 2 + 1e-9;
  const end = bend ? comes(from, to) : "open";
  const put = (x: number, y: number) => own.set({ to: [clamp(Math.round(x * 20) / 20, -2.2, 2.2), clamp(Math.round(y * 20) / 20, -2.2, 2.2)] });
  return (
    <>
      <p>Drag the ring to the place where you want the hand. The pale arm is the beginning, and every correction uses the matrix of that position. Begin with an elbow that is</p>
      <Choose names={BEGIN.map((b) => b.name)} at={BEGIN.findIndex((b) => b.bend === bend)} on={(i) => own.set({ bend: BEGIN[i].bend, n: 1 })} label="The bend of the elbow at the beginning" />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 460 460" className="art art--square" role="group" aria-label="An arm seen from above, and the place that its hand should reach">
          <Reach />
          <Limbs at={from} pale />
          {now && <Limbs at={now} />}
          {all.map((x, i) => (
            <circle key={i} className="spot" cx={X(hand(x)[0])} cy={Y(hand(x)[1])} r={i === all.length - 1 ? 5 : 3} />
          ))}
          <Grip svg={svg} x={X(to[0])} y={Y(to[1])} now={to[0]} says={`${dec(to[0])} to the right and ${dec(to[1])} up`} kind="b" label="The place for the hand" move={(px, py) => put(...back(px, py))} nudge={(d, up) => put(to[0] + (up ? 0 : d / 20), to[1] + (up ? d / 20 : 0))} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
          {!now ? (
            <>
              <p className="big">The corrections cannot begin.</p>
              <p>In the stretched arm the derivative has no inverse. Both angles move the hand up or down at first, and neither moves it to the left or right.</p>
            </>
          ) : (
            <>
              <p className="big">
                After {n} {n === 1 ? "correction" : "corrections"} the hand is {mm(off(now, to))} mm off.
              </p>
              <p className="gaps">
                {all.slice(-5).map((x, i) => {
                  const k = all.length - Math.min(5, all.length) + i;
                  return (
                    <span key={k} style={{ display: "block" }}>
                      {k === 0 ? "at first" : `after ${k}`}: {mm(off(x, to))} mm
                    </span>
                  );
                })}
              </p>
              <p>
                {far
                  ? "This place is farther away than the arm is long. No angles bring the hand there, so the corrections find no rest."
                  : end === "open"
                    ? `The place is within reach, but after ${MANY} corrections the hand is still not there: it is ${mm(off(corrections(from, to, MANY).at(-1)!, to))} mm off. So many steps do not tell what happens later. It may be that the corrections come to rest very slowly, or that they never do.`
                    : end === "other"
                      ? `After ${MANY} corrections the hand is there, as far as one can calculate here, with the elbow bent to the other side. The corrections have left the neighbourhood of the beginning.`
                      : off(now, to) < 4e-5
                        ? "This is less than a hundredth of a millimetre."
                        : `After ${MANY} corrections the hand is there, as far as one can calculate here.`}
              </p>
            </>
          )}
          <p className="hands__acts">
            {now && (
              <button type="button" className="drill__link" onClick={() => own.set({ n: Math.min(n + 1, 40) })}>
                Correct once more
              </button>
            )}
            {n > 0 && now && (
              <button type="button" className="drill__link" onClick={() => own.set({ n: 0 })}>
                Back to the beginning
              </button>
            )}
          </p>
        </div>
      </div>
    </>
  );
}

const TILT = 20 * RAD;
function Field() {
  const { look } = own.use();
  const svg = useRef<SVGSVGElement>(null);
  const b = look * RAD;
  const at: Vec = [TILT, b];
  const [hx, hy] = hand(at);
  const e = 7 * RAD;
  const field = reachable(at, e);
  const [pull, push] = [turnFor(b, -1 / MM), turnFor(b, 1 / MM)];
  const bend = (to: number) => own.set({ look: clamp(Math.round(to), 0, 180) });
  const degrees = (t: number) => `${dec(Math.abs(t) / RAD, 1)}°`;
  return (
    <>
      <p>Now bend the elbow yourself: drag the hand. The coloured field shows where the hand can go if each angle changes by at most 7 degrees.</p>
      <div className="duo">
        <svg ref={svg} viewBox="0 0 460 460" className="art art--square" role="group" aria-label={`The arm with a bend of ${look} degrees, and the field in which its hand can move`}>
          <Reach />
          <Limbs at={at} />
          <path className="patch" d={field.map((f) => `M${f.map(P).join("L")}Z`).join("")} />
          <Grip svg={svg} x={X(hx)} y={Y(hy)} now={look} says={`${look} degrees`} kind="a" label="The bend of the elbow" move={(px, py) => {
            const [x, y] = back(px, py);
            const to = (Math.atan2(y - Math.sin(TILT), x - Math.cos(TILT)) - TILT) / RAD;
            // Counted from -90 to 270 degrees, so that a bend near 180 does not jump.
            bend(((to + 450) % 360) - 90);
          }} nudge={(d) => bend(look + 2 * d)} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
          <p className="big">
            {look === 0 ? "Stretched: the determinant is 0." : look === 180 ? "Folded: the determinant is 0." : `The bend is ${look}°, and the determinant is ${dec(Math.sin(b), look !== 90 && Math.sin(b) > 0.99 ? 4 : 2)}.`}
          </p>
          <p>{pull === null ? "The hand is at the shoulder. It cannot come nearer." : `To pull the hand back by one millimetre, straight towards the shoulder, the elbow turns by ${degrees(pull)}.`}</p>
          <p>{push === null ? "One millimetre farther out is impossible." : `To push it out by one millimetre, it turns by ${degrees(push)}.`}</p>
          <p>
            {look === 0
              ? "At first order the hand moves only across the arm."
              : look === 180
                ? "At first order the shoulder does not move the hand at all."
                : Math.sin(b) < 0.35
                  ? "The field has become a thin strip."
                  : look === 90
                    ? "At first order the field is as large as the square of the angles, and nowhere can it be larger."
                    : "The hand can go a little way in every direction."}
          </p>
        </div>
      </div>
    </>
  );
}

/** One arm in two parts of the text: the corrections with one matrix (`correct`), and the field in which the hand can move (`field`). */
export default function Arm({ show = "correct" }: { show?: "correct" | "field" }) {
  return show === "correct" ? <Correct /> : <Field />;
}
