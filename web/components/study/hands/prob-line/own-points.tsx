"use client";

import { useRef, type ReactNode } from "react";
import { Choose, Grip, kept } from "../kit";
import { clamp, dec } from "../numbers";
import { Say, about, equals, graph, round } from "../prob-shared/parts";
import { PLACES, asFar, beyond3, compare, height, rest, slope, slopes } from "./points";

const own = kept<{ y: number[]; degree: number }>({ y: [1, 3, 2, 5, 4], degree: 1 });
const GIVEN = [
  { name: "those of the text", y: [1, 3, 2, 5, 4] },
  { name: "a bend", y: [4.5, 1.5, 1, 2, 4.5] },
  { name: "nearly a line", y: [1, 2, 2.5, 4, 5] },
  { name: "exactly a line", y: [1, 2, 3, 4, 5] },
  { name: "all equal", y: [3, 3, 3, 3, 3] },
];
const [X, Y] = [(x: number) => 60 + (x + 2.4) * 92, (y: number) => 300 - y * 42];
const DEGREES = ["horizontal", "line", "degree 2", "degree 3", "degree 4"];

/** Small sums of squares need more digits, or they look like 0. */
const digits = (r: number) => (r > 0 && r < 0.1 ? 4 : 2);

function Fit({ y, degree }: { y: number[]; degree: number }) {
  const at3 = height(y, degree, 3);
  const line = height(y, 1, 3);
  const r = rest(y, degree);
  return (
    <>
      <p className="big">
        {r ? `It misses your points by ${about(r, digits(r))}.` : "It meets all your points."} Above 3 it says {about(at3, 1)}.
      </p>
      <p>
        Sums of squares, rounded, from the horizontal line to degree 4: {[0, 1, 2, 3, 4].map((k) => dec(rest(y, k), digits(rest(y, k)))).join(", ")}.{" "}
        {!rest(y, 0) ? "Nothing is left to gain." : !rest(y, 1) ? "The points lie on a line, and the further terms are 0." : degree > 1 && Math.abs(at3 - line) > 6 ? `The sloping line says ${about(line, 1)} above 3. The higher terms helped at the five places, and here they lead far away.` : "None of them is larger than the one before."}
      </p>
    </>
  );
}

function Quotient({ y, degree }: { y: number[]; degree: number }) {
  const d = clamp(degree, 1, 4);
  if (d === 4)
    return (
      <>
        <p className="big">Nothing is left to judge it by.</p>
        <p>Five coefficients for five points leave the residual 0, whatever you have measured, and no dimension by which one could divide it. So F is not defined.</p>
      </>
    );
  const c = compare(y, d as 1 | 2 | 3);
  const below = rest(y, d) / (4 - d);
  if (!c)
    return (
      <>
        <p className="big">The residual is 0.</p>
        <p>{rest(y, 0) ? "Your points lie exactly on the curve. F is not defined. With normal errors this has the chance 0." : "All heights are equal. Nothing is gained and nothing is left, so F is not defined."}</p>
      </>
    );
  return (
    <>
      <p className="big">
        <i>F</i> ≈ {dec(c.gain / d, below < 1 ? 3 : 2)} : {dec(below, below < 0.1 ? 4 : below < 1 ? 3 : 2)} ≈ {dec(c.F, c.F < 10 ? 2 : c.F < 100 ? 1 : 0)}
      </p>
      <p>
        First the gain for {d === 1 ? "the one new dimension" : `each of ${d} new dimensions`}, then the rest for {4 - d === 1 ? "the one dimension that remains" : `each of ${4 - d} dimensions that remain`}. If the true heights are all equal and the errors are independent and normal with one variance, <i>F</i> is at least so large with the chance {c.chance < 0.001 ? "below 0.001" : about(c.chance, Math.abs(c.chance - 0.05) < 5e-4 ? 5 : 3)}. All this is calculated before rounding.{" "}
        {c.chance <= 0.05 ? "By the usual habit you would reject the horizontal line." : "By the usual habit this is not rare enough."} {d === 3 ? "Only one dimension measures the noise, so F must be very large before it is rare." : ""}
      </p>
    </>
  );
}

function Orders({ y }: { y: number[] }) {
  const n = asFar(y);
  const normal = rest(y, 1) ? beyond3(slope(y) / Math.sqrt(rest(y, 1) / 30)) : null;
  return (
    <>
      <p className="big">
        {n === 120 ? "All 120" : `${n} of the 120`} orders have a slope at least as far from 0 as yours: {about(n / 120)}.
      </p>
      <p>
        {!rest(y, 0)
          ? "All heights are equal, so every order gives the slope 0. The count says nothing."
          : normal === null
            ? "The test with normal errors has no residual to divide by. The count needs none."
            : `With normal errors the t law gives ${normal < 0.001 ? "less than 0.001" : about(normal, 3)} for the same slope of ${dec(slope(y))}, if the true line is horizontal.`}{" "}
        {n <= 2 && "Fewer than two are not possible: an order and the same order turned round lie equally far from 0."}
      </p>
    </>
  );
}

function Slope({ y }: { y: number[] }) {
  const [b, r] = [slope(y), rest(y, 1)];
  const s = Math.sqrt(r / 3);
  const wide = (3.182 * s) / Math.sqrt(10);
  return r ? (
    <>
      <p className="big">
        About {dec(b)} ± {dec(wide)}: from {dec(b - wide)} to {dec(b + wide)}
      </p>
      <p>
        Your points miss their line by {about(r)} in all, so <i>s</i>² {equals(r / 3)} and <i>s</i> {equals(s)}. {Math.abs(b) < wide ? "The interval contains 0. So the points could come from a horizontal line." : "The interval does not contain 0."} If you had known beforehand that <i>σ</i> is this number, you would have taken about ±&nbsp;{dec((1.96 * s) / Math.sqrt(10))}.
      </p>
    </>
  ) : (
    <>
      <p className="big">
        The slope is {dec(b)}, and <i>s</i> = 0.
      </p>
      <p>Your points lie exactly on a line, and the interval shrinks to one number. With normal errors this has the chance 0. If it happens, one should doubt the numbers or the model.</p>
    </>
  );
}

/** Five heights that the reader pulls: `fit` and `quotient` compare models, `orders` counts permutations, `slope` gives the interval for the slope. */
export default function OwnPoints({ show = "fit" }: { show?: "fit" | "quotient" | "orders" | "slope" }) {
  const { y, degree } = own.use();
  const svg = useRef<SVGSVGElement>(null);
  const shown = show === "fit" ? degree : show === "quotient" ? clamp(degree, 1, 4) : 1;
  const put = (i: number, to: number) => own.set({ y: y.map((v, j) => (j === i ? clamp(Math.round(to * 2) / 2, 0, 6) : v)) });
  const curve = graph((x) => height(y, shown, x), -2.35, 3.2, X, Y, -0.6, 6.8, 240);
  const words: Record<string, ReactNode> = { fit: <Fit y={y} degree={shown} />, quotient: <Quotient y={y} degree={shown} />, orders: <Orders y={y} />, slope: <Slope y={y} /> };
  const wide = (3.182 * Math.sqrt(rest(y, 1) / 3)) / Math.sqrt(10);
  const [centre, b] = [height(y, 0, 0), slope(y)];
  const counts = new Map<number, number>();
  if (show === "orders") for (const s of slopes(y)) counts.set(Math.round(s * 20) / 20, (counts.get(Math.round(s * 20) / 20) ?? 0) + 1);
  const most = Math.max(1, ...counts.values());
  return (
    <>
      <p>{show === "fit" || show === "slope" ? "Pull the five heights up and down." : "Your five heights again."}</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.y.join() === y.join())} on={(i) => own.set({ y: GIVEN[i].y })} label="Heights to begin with" />
      {show === "fit" && <Choose names={DEGREES} at={degree} on={(i) => own.set({ degree: i })} label="Which curves are allowed" />}
      {show === "quotient" && <Choose names={DEGREES.slice(1)} at={shown - 1} on={(i) => own.set({ degree: i + 1 })} label="Which curves are compared with the horizontal line" />}
      <div className="duo">
        <div>
          <svg ref={svg} viewBox="0 0 600 370" className="art" role="group" aria-label={`Heights ${y.join(", ")}`}>
            <path className="axis" d={`M${X(-2.4)} 322H${X(3.3)}`} />
            {[-2, -1, 0, 1, 2, 3].map((x) => (
              <text key={x} x={X(x)} y={362}>
                {dec(x, 0)}
              </text>
            ))}
            {show === "fit" && <path className="guide" d={`M${X(3)} 30V322`} />}
            {show === "quotient" && <path className="pb-line pb-line--other" d={`M${X(-2.35)} ${round(Y(centre))}H${X(2.35)}`} />}
            {show === "slope" && (
              <svg x={0} y={Y(6.8)} width={600} height={Y(-0.5) - Y(6.8)} viewBox={`0 ${Y(6.8)} 600 ${Y(-0.5) - Y(6.8)}`}>
                <path className="pb-band" d={[-1, 1].map((side) => `M${X(0)} ${round(Y(centre))}L${X(side * 2.35)} ${round(Y(centre + side * 2.35 * (b - wide)))}L${X(side * 2.35)} ${round(Y(centre + side * 2.35 * (b + wide)))}Z`).join("")} />
              </svg>
            )}
            <path className="pb-line" d={show === "fit" ? curve : graph((x) => height(y, shown, x), -2.35, 2.35, X, Y, -0.6, 6.8, 240)} />
            {show !== "orders" && y.map((v, i) => <path key={i} className="hop hop-b" d={`M${X(PLACES[i])} ${round(Y(v))}V${round(Y(height(y, shown, PLACES[i])))}`} />)}
            {y.map((v, i) => (
              <Grip key={i} svg={svg} x={X(PLACES[i])} y={round(Y(v))} now={v} min={0} max={6} kind="a" label={`Height above ${dec(PLACES[i], 0)}`} move={(_, py) => put(i, (300 - py) / 42)} nudge={(d) => put(i, v + d / 2)} />
            ))}
          </svg>
          {show === "orders" && (
            <svg viewBox="0 0 600 150" className="art" role="img" aria-label="How often each slope occurs among the 120 orders">
              <path className="axis" d="M20 110H580" />
              {[...counts].map(([s, k]) => (
                <rect key={s} className={`pb-bar${Math.abs(s) >= Math.abs(b) - 0.026 ? " pb-bar--other" : ""}`} x={round(300 + s * 150 - 3)} width={6} y={round(110 - (90 * k) / most)} height={round((90 * k) / most)} />
              ))}
              {[-1, 0, 1].map((s) => (
                <text key={s} x={300 + s * 150} y={146}>
                  {s ? `slope ${dec(s, 0)}` : 0}
                </text>
              ))}
            </svg>
          )}
        </div>
        <Say tall={show === "quotient" ? 17.8 : 14} narrow={show === "quotient" ? 27.1 : 18.8}>{words[show]}</Say>
      </div>
    </>
  );
}
