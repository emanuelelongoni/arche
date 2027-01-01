"use client";

import { Fragment, useMemo, useRef } from "react";
import { Choose, Grip, Scrub, kept, signed } from "../kit";
import { clamp } from "../numbers";
import { between, dent, fraction, hull, ownPi, reached, size, tips, type Star, type Vec } from "./shape";
import "./near.css";

const GIVEN: { name: string; s: Star }[] = [
  { name: "a star", s: [3, 1, 3, 1] },
  { name: "streets only", s: [3, 0, 3, 0] },
  { name: "one diagonal", s: [2, 2, 2, 0] },
  { name: "a king", s: [2, 2, 2, 2] },
];
/** The reader's own steps: how far they lead along the streets and the diagonals. */
const own = kept<{ s: Star; n: number }>({ s: GIVEN[0].s, n: 1 });
const NAMES = ["Steps to the right and to the left", "Steps along the rising diagonal", "Steps up and down", "Steps along the falling diagonal"];
const [C, U] = [230, 46];
const X = (x: number) => C + x * U;
const Y = (y: number) => C - y * U;
const round = (v: Vec[]) => `M${v.map(([x, y]) => `${X(x).toFixed(1)} ${Y(y).toFixed(1)}`).join("L")}Z`;
const name = ([x, y]: Vec) => `(${signed(x)}, ${signed(y)})`;
/** A length as the fraction that it is. */
const Exact = ({ v }: { v: number }) => {
  const [n, d] = fraction(v);
  const whole = Math.floor(n / d);
  return (
    <>
      {(whole > 0 || !n) && whole}
      {n % d > 0 && (
        <span className="fr">
          <sup>{n % d}</sup>⁄<sub>{d}</sub>
        </span>
      )}
    </>
  );
};

/**
 * One star in four parts of the text: the places within n steps (`steps`), whether it is the ball of a length (`length`),
 * how long its edge is for itself (`pi`), and how its length compares with |x| + |y| (`compare`).
 */
export default function OwnShape({ show = "steps" }: { show?: "steps" | "length" | "pi" | "compare" }) {
  const { s, n } = own.use();
  const svg = useRef<SVGSVGElement>(null);
  const star = tips(s);
  const flat = star.length < 4;
  const h = flat ? star : hull(star);
  const d = flat ? null : dent(star);
  const filled = !!d && show !== "length" && show !== "steps";
  const places = useMemo(() => (show === "steps" ? reached(s, n).map(([x, y]) => `M${X(x / n).toFixed(1)} ${Y(y / n).toFixed(1)}h0`).join("") : ""), [s, n, show]);
  const set = (i: number, to: number) => own.set({ s: s.map((v, j) => (j === i ? clamp(Math.round(to), 0, 4) : v)) as Star });
  const at: Vec[] = [
    [s[0], 0],
    [s[1], s[1]],
    [0, s[2]],
    [-s[3], s[3]],
  ];
  const along = [(x: number) => (x - C) / U, (x: number, y: number) => ((x - C) / U + (C - y) / U) / 2, (_: number, y: number) => (C - y) / U, (x: number, y: number) => ((C - x) / U + (C - y) / U) / 2];
  const { c, C: most } = flat ? { c: 0, C: 0 } : between(h);
  const diamond = (r: number): Vec[] => [[r, 0], [0, r], [-r, 0], [0, -r]];

  const say = () => {
    if (flat)
      return (
        <>
          <p className="big">{star.length ? "All your steps lie on one line." : "You have no steps at all."}</p>
          <p>{show === "steps" ? (star.length ? "So you never leave it." : "You stay where you are.") : "A length in the plane needs two arms that do not lie on one line. Pull another tip out."}</p>
        </>
      );
    if (show === "steps")
      return (
        <>
          <p className="big">{d ? (n < 4 ? "Your star has dents. Take more steps." : "The dents fill up.") : "Your tips make no dent."}</p>
          <p>
            {d
              ? `To get between the tips ${name(d.v)} and ${name(d.w)}, take some steps along one arm and the others along the other. With many steps every share is met as closely as you like.`
              : "The dots stay on or inside the broken line, however many steps you take. And with enough steps they come as close as you like to every point of this region."}
          </p>
        </>
      );
    if (show === "length")
      return d ? (
        <>
          <p className="big">Not a length: there is a dent.</p>
          <p>
            <i>v</i> = {name(d.v)} and <i>w</i> = {name(d.w)} lie on the edge, so each gets 1. But <i>v</i> + <i>w</i> = {name([d.v[0] + d.w[0], d.v[1] + d.w[1]])} gets <Exact v={d.sum} />, and this is more than 2. The point half-way between <i>v</i> and <i>w</i> lies outside.
          </p>
        </>
      ) : (
        <>
          <p className="big">A length. There is no dent.</p>
          <p>
            For it (1, 0) has the length <Exact v={size(star, [1, 0])} />, (0, 1) the length <Exact v={size(star, [0, 1])} />, and their sum (1, 1) the length <Exact v={size(star, [1, 1])} />, which is not more than both together.
          </p>
        </>
      );
    if (show === "pi")
      return (
        <>
          <p className="big">In the place of π you get <Exact v={ownPi(h)} />.</p>
          <p>
            {filled && "The dents of your star are filled, because only then it is the ball of a length. "}
            {Math.abs(ownPi(h) - 4) < 1e-9 ? "This is as much as a shape can give." : Math.abs(ownPi(h) - 3) < 1e-9 ? "This is as little as a shape can give." : "Can you reach 3, or 4?"} The sides, each measured with your own length, are {h.slice(0, h.length / 2).map((p, i) => (
              <Fragment key={i}>
                {i > 0 && ", "}
                <Exact v={size(h, [h[i + 1][0] - p[0], h[i + 1][1] - p[1]])} />
              </Fragment>
            ))}
            , and the same once more.
          </p>
        </>
      );
    return (
      <>
        <p className="big">
          {Math.abs(c - most) < 1e-9 ? (
            <>
              your length = <Exact v={c} /> · (|<i>x</i>| + |<i>y</i>|)
            </>
          ) : (
            <>
              <Exact v={c} /> · (|<i>x</i>| + |<i>y</i>|) ≤ your length ≤ <Exact v={most} /> · (|<i>x</i>| + |<i>y</i>|)
            </>
          )}
        </p>
        <p>
          {filled && "The dents of your star are filled. "}
          {Math.abs(c - most) < 1e-9 ? "Your shape is a diamond itself. So your length and |x| + |y| agree about all limits." : "One diamond fits into your shape, and another one goes round it. So your length and |x| + |y| agree about all limits."}
        </p>
      </>
    );
  };
  return (
    <>
      <p>
        {show === "steps" ? (
          <>
            Pull the four tips. The dots show where you can get with at most <Scrub value={n} min={1} max={12} label="How many steps" on={(k) => own.set({ n: k })} /> {n === 1 ? "step" : "steps"}. The coordinates of every dot are divided by this number, also if fewer steps lead there, so that the arms look equally long.
          </>
        ) : show === "length" ? (
          "Here are your tips from the beginning, joined by straight lines. Let every vector on this edge have the length 1. Is this a length?"
        ) : show === "pi" ? (
          "Measure the edge of your own shape with its own length, and divide by the diameter 2."
        ) : (
          "Your own length, and the sum of the absolute values of the coordinates."
        )}
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.s.join() === s.join())} on={(i) => own.set({ s: GIVEN[i].s })} label="Steps to begin with" />
      <div className="duo duo--even">
        <svg ref={svg} viewBox="0 0 460 460" className="art art--square" role="group" aria-label={star.length ? `Tips at ${star.slice(0, star.length / 2).map(name).join(", ")} and opposite` : "No tips"}>
          <path className="squares" d={Array.from({ length: 9 }, (_, i) => `M${X(i - 4)} ${Y(4)}V${Y(-4)}M${X(-4)} ${Y(i - 4)}H${X(4)}`).join("")} />
          {show === "compare" && !flat && (
            <>
              <path className="hop hop-b" d={round(diamond(1 / most))} />
              <path className="hop hop-b" d={round(diamond(1 / c))} />
            </>
          )}
          {!flat && (show === "steps" ? <path className="goal" strokeDasharray="7 6" d={round(h)} /> : <path className="shape" d={round(filled ? h : star)} />)}
          {show === "steps" && <path className="places" strokeWidth={Math.max(4, 12 - n)} d={places} />}
          {show === "length" && d && (
            <>
              <path className="hop hop-b" strokeDasharray="6 5" d={`M${X(d.v[0])} ${Y(d.v[1])}L${X(d.w[0])} ${Y(d.w[1])}`} />
              <circle className="found" cx={X((d.v[0] + d.w[0]) / 2)} cy={Y((d.v[1] + d.w[1]) / 2)} r={8} />
            </>
          )}
          <circle cx={C} cy={C} r={3.5} className="origin" />
          {at.map((v, i) => (
            <Grip key={i} svg={svg} x={X(v[0]) + (s[i] ? 0 : [12, 9, 0, -9][i])} y={Y(v[1]) - (s[i] ? 0 : [0, 9, 12, 9][i])} now={s[i]} min={0} max={4} kind={s[i] ? "a" : "b"} label={NAMES[i]} move={(x, y) => set(i, along[i](x, y))} nudge={(k) => set(i, s[i] + k)} />
          ))}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "12em" } as React.CSSProperties}>
          {say()}
        </div>
      </div>
    </>
  );
}
