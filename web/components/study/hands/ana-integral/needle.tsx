"use client";

import { useRef } from "react";
import { Choose, Grip, Scrub, kept } from "../kit";
import { clamp } from "../numbers";
import { Board, n1 } from "../ana-plane/parts";
import { num, same } from "../ana-plane/two";
import { speedAt, steady, sums, way, type Speed } from "./speed";
import "./integral.css";

const GIVEN: { name: string; v: Speed }[] = [
  { name: "always faster", v: [0, 10, 20, 50, 90, 110, 120] },
  { name: "a traffic light", v: [60, 60, 20, 0, 40, 60, 60] },
  { name: "there and back", v: [60, 60, 30, 0, -30, -60, -60] },
];
const PIECES = [1, 2, 3, 4, 6, 12, 60, 360];
/** The reader's own trip: the speed at seven times. `wild` is a needle that jumps between 0 and 120 in every moment. */
const own = kept({ v: GIVEN[0].v, wild: false, n: 4, t: 25 });
const [X, Y] = [(t: number) => n1(40 + t * 6.4), (v: number) => n1(190 - v * 1.25)];

/** The two sums of the passenger (`sums`), and the milometer that runs with the end of the area (`runs`). */
export default function Needle({ show = "sums" }: { show?: "sums" | "runs" }) {
  const { v, wild, n, t } = own.use();
  const box = useRef<SVGSVGElement>(null);
  const runs = show === "runs";
  const cut = PIECES[n];
  const { boxes, lower, upper } = wild ? { boxes: Array.from({ length: cut }, (): [number, number] => [0, 120]), lower: 0, upper: 120 } : sums(v, cut);
  const gap = upper - lower;
  const W = 60 / cut;
  const even = !wild && steady(v);
  // The boxes of the column fit without overlap exactly if together they are as high as the whole of what the needle passes over.
  const over = !wild && gap * cut > Math.max(...v) - Math.min(...v) + 1e-6;
  const line = v.map((s, i) => `${X(i * 10)} ${Y(s)}`).join("L");
  const put = (i: number, s: number) => own.set({ v: v.map((x, j) => (j === i ? clamp(Math.round(s / 10) * 10, -60, 120) : x)) });
  const now = speedAt(v, t);
  const made = way(v, t);
  // The curve of the milometer stands below, with a height of its own.
  const ways = Array.from({ length: 121 }, (_, i) => way(v, i / 2));
  const top = Math.max(20, ...ways.map(Math.abs));
  const Z = (s: number) => n1(400 - (s * 80) / top);
  const slope = (now / 60) * (80 / top);
  const reach = Math.min(55, 60 / Math.max(0.01, Math.hypot(6.4, slope)) );
  const h = runs ? 490 : 280;
  const many = cut > 60 ? " box-many" : "";
  return (
    <>
      <p>{runs ? "Your trip again. Pull the point on the line of time: above it is the needle, below it the milometer." : "Your own trip of one hour. Pull the points, and choose how often the passenger writes something down."}</p>
      <Choose names={[...GIVEN.map((g) => g.name), "a needle gone mad"]} at={wild ? 3 : GIVEN.findIndex((g) => same(g.v, v))} on={(i) => own.set(i === 3 ? { wild: true } : { v: GIVEN[i].v, wild: false })} label="A trip to begin with" />
      <Board
        w={560}
        h={h}
        box={box}
        label={runs ? `The speed, and below it the way: ${num(made)} km after ${t} minutes` : `The speed over one hour with the boxes of ${cut} pieces`}
        over={
          !wild && (
            <>
              {v.map((s, i) => (
                <Grip key={i} svg={box} x={X(i * 10)} y={Y(s)} now={s} min={-60} max={120} says={`${s} km/h`} kind="a" label={`The speed after ${i * 10} minutes`} move={(_, y) => put(i, (190 - y) / 1.25)} nudge={(d) => put(i, s + 10 * d)} />
              ))}
              {runs && <Grip svg={box} x={X(t)} y={290} now={t} min={0} max={60} says={`${t} minutes`} kind="b" label="The time" move={(x) => own.set({ t: clamp(Math.round((x - 40) / 6.4), 0, 60) })} nudge={(d) => own.set({ t: clamp(t + d, 0, 60) })} />}
            </>
          )
        }
      >
        {wild ? (
          <>
            {!runs && boxes.map((_, i) => <rect key={i} x={X(i * W)} y={Y(120)} width={n1(W * 6.4)} height={150} className={`box-more${many}`} />)}
            <path className="pl-line pl-line--dash" d={`M${X(0)} ${Y(120)}H${X(60)}M${X(0)} ${Y(0)}H${X(60)}`} />
          </>
        ) : runs ? (
          <path className="box-low" d={`M${X(0)} ${Y(0)}${Array.from({ length: t + 1 }, (_, i) => `L${X(i)} ${Y(speedAt(v, i))}`).join("")}V${Y(0)}Z`} />
        ) : (
          boxes.map(([lo, hi], i) => (
            <g key={i}>
              <rect x={X(i * W)} y={Math.min(Y(lo), Y(0))} width={n1(W * 6.4)} height={Math.abs(Y(lo) - Y(0))} className={`box-low${many}`} />
              <rect x={X(i * W)} y={Y(hi)} width={n1(W * 6.4)} height={n1(Y(lo) - Y(hi))} className={`box-more${many}`} />
              <rect x={460} y={Y(hi)} width={n1(W * 6.4 * 0.22) + 2} height={n1(Y(lo) - Y(hi))} className={`box-more${many}`} />
            </g>
          ))
        )}
        <path className="pl-axes" d={`M20 ${Y(0)}H444`} />
        {!wild && <path className="pl-line pl-line--a" d={`M${line}`} />}
        {runs && !wild && (
          <>
            <path className="pl-axes" d={`M20 290H444M20 ${Z(0)}H444M${X(t)} ${Y(now)}V${Z(made)}`} />
            <path className="pl-line pl-line--a" d={`M${ways.map((s, i) => `${X(i / 2)} ${Z(s)}`).join("L")}`} />
            <path className="pl-line pl-line--b" d={`M${n1(X(t) - reach * 6.4)} ${n1(Z(made) + reach * slope)}L${n1(X(t) + reach * 6.4)} ${n1(Z(made) - reach * slope)}`} />
            <circle cx={X(t)} cy={Z(made)} r={6} className="dot-a" />
          </>
        )}
        {[0, 60, 120].map((s) => (
          <text key={s} x={20} y={Y(s) + 5}>
            {s}
          </text>
        ))}
      </Board>
      <div className="duo__say" aria-live="polite" style={{ "--say": runs ? "6.5em" : "10em" } as React.CSSProperties}>
        {!runs && (
          <p>
            The passenger looks at <Scrub value={n} min={0} max={PIECES.length - 1} px={26} label="How many pieces" show={(i) => PIECES[i]} on={(i) => own.set({ n: i })} /> {cut === 1 ? "piece, the whole hour" : `pieces of ${W >= 1 ? `${num(W)} ${W === 1 ? "minute" : "minutes"}` : "ten seconds"}`}.
          </p>
        )}
        {runs ? (
          wild ? (
            <>
              <p className="big">There is no milometer for this needle.</p>
              <p>No number lies alone between the lower and the upper sums, so the area up to a time has no meaning. Choose another trip.</p>
            </>
          ) : (
            <>
              <p className="big">
                After {t} minutes the milometer shows {num(made)} km, and it runs at {num(now, 1)} km/h.
              </p>
              <p>
                {now === 0 ? "The needle is at 0, so for a moment the milometer stands still: the brown line is level." : now < 0 ? "You are driving back. The area counts as negative there, and the milometer runs backwards." : "The brown line has the slope of the curve below. It is the height of the curve above."}
              </p>
            </>
          )
        ) : (
          <>
            <p className="big">
              The way lies between {num(lower)} and {num(upper)} km.
            </p>
            <p>
              {wild
                ? "In every moment, however short, the needle is at 0 for some instants and at 120 for others. Look as often as you like: nothing comes closer. This function has no integral."
                : even
                  ? `The two sums differ by ${num(gap)} km. On the right the small boxes are pushed together. They fit on top of each other, for the speed never turns: ${num(Math.abs(v[6] - v[0]))} km/h, for ${W >= 1 ? `${num(W)} ${W === 1 ? "minute" : "minutes"}` : "ten seconds"}.`
                  : `The two sums differ by ${num(gap)} km. ${over ? "On the right the small boxes are pushed together, and now some lie over each other, for the speed turns." : "Your speed turns, but no two boxes on the right lie over each other yet. Look more often."} But your curve is continuous, so the sums still come as close as you like.`}
            </p>
          </>
        )}
      </div>
    </>
  );
}
