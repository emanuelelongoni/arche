"use client";

import { useRef } from "react";
import { Choose, Grip, kept } from "../kit";
import { dec } from "../numbers";
import { Say, and } from "../ring-shared/parts";
import { PLACES, WAYS, angle, degrees, factorisations, line, same, sorted, wrap } from "./points";
import "./circle.css";

/** Four points of the circle, and one of the three ways to join them in pairs. */
const own = kept({ p: [0, 6, 12, 18], way: 1 });
const GIVEN = [
  { name: "those of sin 2t", p: [0, 6, 12, 18] },
  { name: "four others", p: [1, 4, 9, 20] },
  { name: "two at one place", p: [0, 0, 8, 14] },
];
const [C, R] = [150, 104];
const at = (k: number, r = R) => [C + r * Math.cos(angle(k)), C - r * Math.sin(angle(k))].map((x) => Number(x.toFixed(2)));
const [W, H] = [420, 220];
const T = Array.from({ length: 121 }, (_, i) => (i / 120) * 2 * Math.PI);

/** A curve over one turn, enlarged so that its highest or lowest place touches the edge. */
function curve(f: (t: number) => number) {
  const all = T.map(f);
  const top = Math.max(...all.map(Math.abs)) || 1;
  return `M${all.map((y, i) => `${((i / 120) * W).toFixed(1)} ${(H / 2 - (y / top) * (H / 2 - 8)).toFixed(1)}`).join("L")}`;
}
/** The line of two points, or the tangent. */
function chord(a: number, b: number) {
  if (a !== b) return `M${at(a).join(" ")}L${at(b).join(" ")}`;
  const [x, y] = at(a);
  const [dx, dy] = [Math.sin(angle(a)) * 60, Math.cos(angle(a)) * 60];
  return `M${(x - dx).toFixed(1)} ${(y - dy).toFixed(1)}L${(x + dx).toFixed(1)} ${(y + dy).toFixed(1)}`;
}

/**
 * Four zeros on the circle, joined in pairs: `pairs` shows that the product does not depend on the way of joining,
 * `prime` asks whether the line of the first two points divides a factor, `pieces` takes the factors apart with complex numbers.
 */
export default function OwnFour({ show = "pairs" }: { show?: "pairs" | "prime" | "pieces" }) {
  const { p, way } = own.use();
  const svg = useRef<SVGSVGElement>(null);
  const w = WAYS[way].map((i) => p[i]);
  const [one, two] = [w.slice(0, 2), w.slice(2)];
  const ways = factorisations(p);
  const move = (i: number, k: number) => own.set({ p: p.map((x, j) => (j === i ? wrap(k) : x)) });
  const zeros = (l: number[]) => (l[0] === l[1] ? `twice the zero ${degrees(l[0])}` : `the zeros ${degrees(l[0])} and ${degrees(l[1])}`);
  const mine = [p[0], p[1]];
  const divides = same(mine, one) || same(mine, two);
  // The first point is in the first factor, the second one in the second.
  const [atTwo, atOne] = [line(one[0], one[1], angle(p[1])), line(two[0], two[1], angle(p[0]))];
  return (
    <>
      <p>
        {show === "pairs" ? "Pull the four points where the function is to be 0. Then join them in pairs in another way." : show === "prime" ? "Your four points again. The broken line is the function of points 1 and 2." : "Your four points once more, and the same three ways to join them."}
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.p.join() === p.join())} on={(i) => own.set({ p: GIVEN[i].p })} label="Four points to begin with" />
      <div className="duo circleduo">
        <svg ref={svg} viewBox="0 0 300 300" className="art art--square" role="group" aria-label={`Points at ${and(p.map(degrees))}`}>
          <circle cx={C} cy={C} r={R} className="axis" />
          {show !== "pieces" && <path d={chord(one[0], one[1])} className="chord-a" />}
          {show !== "pieces" && <path d={chord(two[0], two[1])} className="chord-b" />}
          {show === "prime" && <path d={chord(mine[0], mine[1])} className="chord-own" />}
          {p.map((k, i) => {
            // Points at one place have their numbers side by side along the circle, inside the frame.
            const here = p.flatMap((x, j) => (x === k ? [j] : []));
            const side = 17 * (here.indexOf(i) - (here.length - 1) / 2);
            const [x, y] = [at(k, R + 27)[0] - side * Math.sin(angle(k)), at(k, R + 27)[1] - side * Math.cos(angle(k))].map((z) => Number(z.toFixed(2)));
            return (
              <text key={i} x={x} y={y + 6} className="cap">
                {i + 1}
              </text>
            );
          })}
          {p.map((k, i) => (
            <Grip key={i} svg={svg} x={at(k)[0]} y={at(k)[1]} now={k * 15} min={0} max={360} says={degrees(k)} kind={show === "pieces" || w.indexOf(k) < 2 ? "a" : "b"} label={`Point ${i + 1}`} move={(x, y) => move(i, Math.round((Math.atan2(C - y, x - C) / (2 * Math.PI)) * PLACES))} nudge={(d) => move(i, k + d)} />
          ))}
        </svg>
        <svg viewBox={`-6 0 ${W + 12} ${H + 26}`} className="art art--square" role="img" aria-label={show === "prime" ? `Three functions over one turn: the two factors, with ${zeros(one)} and ${zeros(two)}, and the function of points 1 and 2, with ${zeros(mine)}.` : `The product over one turn. It is 0 at ${and([...new Set(sorted(p))].map(degrees))}.`}>
          <path d={`M0 ${H / 2}H${W}`} className="axis" />
          {show !== "prime" && <path d={curve((t) => line(p[0], p[1], t) * line(p[2], p[3], t))} className="curve-all" />}
          {show !== "pieces" && <path d={curve((t) => line(one[0], one[1], t))} className="chord-a" />}
          {show !== "pieces" && <path d={curve((t) => line(two[0], two[1], t))} className="chord-b" />}
          {show === "prime" && <path d={curve((t) => line(mine[0], mine[1], t))} className="chord-own" />}
          {[...new Set(p)].map((k) => (
            <circle key={k} cx={(k / PLACES) * W} cy={H / 2} r={5} className="bar" />
          ))}
          <text x={12} y={H + 22} className="num--pale" style={{ textAnchor: "start" }}>
            0°
          </text>
          <text x={W - 4} y={H + 22} className="num--pale" style={{ textAnchor: "end" }}>
            360°
          </text>
        </svg>
      </div>
      <Choose names={["1 with 2, 3 with 4", "1 with 3, 2 with 4", "1 with 4, 2 with 3"]} at={way} on={(i) => own.set({ way: i })} label="Which points are joined" />
      <Say high="8em">
        {show === "pairs" && (
          <>
            <p className="big">{ways === 3 ? "One function, and three factorisations." : ways === 2 ? "Here only two of the three ways are different." : "Here the three ways are one."}</p>
            <p>
              The thick curve is the product. The two factors have {zeros(one)}, and {zeros(two)}. {ways === 3 ? "Join the points in another way: the factors change, and the product does not." : ways === 2 ? "Another way of joining can change the factors, but not the product." : "All three ways give the same factors."} Each curve is enlarged by a constant.
            </p>
            {(one[0] === one[1] || two[0] === two[1]) && <p>Where the two points of one line come together, the line becomes a tangent, and its function is 0 there without changing its sign.</p>}
          </>
        )}
        {show === "prime" &&
          (divides ? (
            <>
              <p className="big">Here the function of points 1 and 2 is itself one of the factors.</p>
              <p>{ways > 1 ? "This says nothing about whether it is prime. Join the points in another way." : "All ways are the same for these points. Pull one of them away."}</p>
            </>
          ) : (
            <>
              <p className="big">It divides the product, and neither factor. So it is not prime.</p>
              <p>
                {p[0] === p[1]
                  ? `It is 0 twice at ${degrees(p[0])}. Each of the two factors is 0 there only once.`
                  : `Its multiples are 0 at ${degrees(p[0])} and at ${degrees(p[1])}. But the factor with point 1 has at ${degrees(p[1])} a value of about ${dec(atTwo)}, and the other one has at ${degrees(p[0])} a value of about ${dec(atOne)}.`}
              </p>
            </>
          ))}
        {show === "pieces" && (
          <>
            <p className="big">Every way ends in the same four pieces, one for each point.</p>
            <p>
              With complex coefficients the factor with {zeros(one)} is a unit times {one.map((k) => `(u − ${name(k)})`).join("")}, and the other one is a unit times {two.map((k) => `(u − ${name(k)})`).join("")}. A piece needs no partner any more. So there is nothing left to choose{ways === 3 ? ", and the three factorisations become one" : ""}.
            </p>
          </>
        )}
      </Say>
    </>
  );
}

/** The point u of the circle, by name where it has a short one. */
const name = (k: number) => ({ 0: "1", 6: "i", 12: "(−1)", 18: "(−i)" })[k] ?? `u${"₁₂₃₄₅₆₇₈₉"[own.now().p.indexOf(k)]}`;
