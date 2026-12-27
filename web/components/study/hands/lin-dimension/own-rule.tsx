"use client";

import { useRef, type CSSProperties } from "react";
import { Choose, Frac, Grip, Scrub, kept, signed } from "../kit";
import { clamp } from "../numbers";
import { before, det, lost, origin, over, returns, same, send, steps, trail, visible, type Pair, type Rule } from "./rules";
import "./own-rule.css";

const GIVEN: { name: string; r: Rule }[] = [
  { name: "sum and difference", r: { a: 1, b: 1, c: 1, d: -1 } },
  { name: "doubling", r: { a: 2, b: 0, c: 0, d: 2 } },
  { name: "double the second", r: { a: 1, b: 0, c: 0, d: 2 } },
  { name: "a shear", r: { a: 1, b: 1, c: 0, d: 1 } },
  { name: "the sum, twice", r: { a: 1, b: 1, c: 1, d: 1 } },
];
/** The reader's own rule, and the point that they follow. */
const own = kept({ ...GIVEN[0].r, x: 1, y: 0 });
const [W, H, S] = [8, 6, 40];
const at = ([x, y]: Pair) => [(W + 0.5 + x) * S, (H + 0.5 - y) * S];
const inside = ([x, y]: Pair) => Math.abs(x) <= W && Math.abs(y) <= H;
const POINTS = Array.from({ length: (2 * W + 1) * (2 * H + 1) }, (_, i): Pair => [(i % (2 * W + 1)) - W, Math.floor(i / (2 * W + 1)) - H]);
const say = ([x, y]: Pair) => `(${signed(x)}, ${signed(y)})`;
const plus = (v: number) => (v < 0 ? "− " : "+ ") + Math.abs(v);

function RuleLine({ r }: { r: Rule }) {
  const one = (k: keyof Rule, label: string, second = false) => <Scrub value={r[k]} min={-3} max={3} label={label} show={second ? plus : signed} on={(v) => own.set({ [k]: v })} />;
  return (
    <p className="rule">
      <span>
        <i>f</i>(<i>x</i>, <i>y</i>) = (
      </span>
      <span>
        {one("a", "x in the first entry")} <i>x</i> {one("b", "y in the first entry", true)} <i>y</i>,
      </span>{" "}
      <span>
        {one("c", "x in the second entry")} <i>x</i> {one("d", "y in the second entry", true)} <i>y</i>)
      </span>
    </p>
  );
}

/** What the trail theorem gives for the reader's rule and point. */
function Whole({ r, y }: { r: Rule; y: Pair }) {
  const n = det(r);
  if (!n)
    return (
      <>
        <p className="big">Your rule is not one-to-one, so the theorem says nothing about it.</p>
        <p>
          {say(lost(r))} goes to (0, 0), and so does (0, 0). {steps(r, y) ? `Your point ${say(y)} is reached.` : `Your point ${say(y)} is missed, ${returns(r, y) ? "but its trail comes back to a point where it has been." : "and here its trail happens to run on for ever."}`}
        </p>
      </>
    );
  const { steps: k, start } = origin(r, y);
  if (Math.abs(n) === 1)
    return (
      <>
        <p className="big">Nothing is missed, so no trail begins.</p>
        <p>
          The determinant <i>ad</i> − <i>bc</i> is {signed(n)}. So one can calculate back with whole numbers. Your point {say(y)} comes from {say(before(r, y)!)}, and one can go back in this way for ever.
        </p>
      </>
    );
  if (!start)
    return (
      <>
        <p className="big">Any number of steps can lead to {say(y)}.</p>
        <p>
          {same(send(r, y), y) ? "It goes to itself." : `It goes to ${say(send(r, y))} and then back to itself.`} So it lies on no trail that begins at a missed point. Take one of the smallest points instead.
        </p>
      </>
    );
  if (!k)
    return (
      <>
        <p className="big">{say(y)} is missed, and its trail never ends.</p>
        <p>
          After it come {trail(r, y, 5).slice(1).map(say).join(", ")} and so on. No point comes twice, for the point after <i>n</i> steps can be reached in <i>n</i> steps and not in <i>n</i>&nbsp;+&nbsp;1.
        </p>
      </>
    );
  return (
    <>
      <p className="big">
        {say(y)} is reached in {k} {k === 1 ? "step" : "steps"}, and not in {k + 1}.
      </p>
      <p>It lies on the trail of {say(start)}, and that point is missed.</p>
    </>
  );
}

/** Why the same trail cannot go on if fractions are allowed. */
function Fractions({ r, y }: { r: Rule; y: Pair }) {
  const [t, n] = [r.a + r.d, det(r)];
  const [f, ff] = [send(r, y), send(r, send(r, y))];
  const [p, q] = over(r, y);
  const term = (k: number, what: React.ReactNode) =>
    k !== 0 && (
      <>
        {" "}
        {k < 0 ? "−" : "+"} {Math.abs(k) !== 1 && Math.abs(k)} {what}
      </>
    );
  const Y = <i>y</i>;
  const F = <i>f</i>;
  return (
    <>
      <p>
        {F}({Y}) = {say(f)} and {F}({F}({Y})) = {say(ff)}. In the plane three vectors are always dependent, and here is a relation:
      </p>
      <p className="big">
        {F}({F}({Y})){term(-t, <>{F}({Y})</>)}
        {term(n, Y)} = 0
      </p>
      {n === 0 ? (
        <p>
          The number before {Y} would be <i>ad</i> − <i>bc</i>, and this is 0. So there is nothing to divide by, and the relation does not say from where {Y} comes. Your rule is not one-to-one for fractions either.
        </p>
      ) : (
        <p>
          The number before {Y} is <i>ad</i> − <i>bc</i> = {signed(n)}. The other terms are images. {Math.abs(n) === 1 ? <>So one can solve for {Y} without any fractions.</> : <>So {signed(n)} times {Y} is reached with whole numbers, and with fractions one may divide.</>} Your {Y} comes from (<Frac n={p} d={n} />, <Frac n={q} d={n} />)
          {Math.abs(n) === 1 ? "." : before(r, y) ? <>. Here this pair is whole, and {Y} was not missed at all.</> : <>. Among the pairs of whole numbers this pair does not exist, and {Y} is missed.</>}
        </p>
      )}
    </>
  );
}

/** The reader's own rule on pairs: what is missed and the trail (`trail`), and what fractions change (`fractions`). */
export default function OwnRule({ show = "trail" }: { show?: "trail" | "fractions" }) {
  const { x, y, ...r } = own.use();
  const svg = useRef<SVGSVGElement>(null);
  const point: Pair = [x, y];
  const put = (p: number, q: number) => own.set({ x: clamp(p, -W, W), y: clamp(q, -H, H) });
  if (show === "fractions")
    return (
      <>
        <p>This is still your rule. You may change it here as well, and the point too.</p>
        <RuleLine r={r} />
        <p className="rule">
          <i>y</i> = (<Scrub value={x} min={-W} max={W} label="First entry of the point" on={(v) => put(v, y)} />, <Scrub value={y} min={-H} max={H} label="Second entry of the point" on={(v) => put(x, v)} />)
        </p>
        <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as CSSProperties}>
          <Fractions r={r} y={point} />
        </div>
      </>
    );
  const { start, steps: k } = det(r) ? origin(r, point) : { start: point, steps: 0 };
  // The trail up to the point and eleven steps beyond, as far as the drawing shows it.
  const path = start ? trail(r, start, k + 12) : [];
  const parts = path.slice(1).flatMap((q, i) => visible(path[i], q, W + 0.5, H + 0.5) ?? []);
  const [gx, gy] = at(point);
  return (
    <>
      <p>Pull the numbers to make a rule of your own, or begin with one of these. Then drag the point.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => (Object.keys(g.r) as (keyof Rule)[]).every((k) => g.r[k] === r[k]))} on={(i) => own.set(GIVEN[i].r)} label="A rule to begin with" />
      <RuleLine r={r} />
      <div className="duo">
        <svg ref={svg} viewBox={`0 0 ${(2 * W + 1) * S} ${(2 * H + 1) * S}`} className="art art--square" role="group" aria-label={`Pairs of whole numbers, and the trail through ${say(point)}`}>
          <path className="axis" d={`M0 ${at([0, 0])[1]}H${(2 * W + 1) * S}M${at([0, 0])[0]} 0V${(2 * H + 1) * S}`} />
          <g className="lattice">
            {POINTS.map((p) => {
              const k = Math.min(3, steps(r, p));
              return <circle key={p.join()} cx={at(p)[0]} cy={at(p)[1]} r={[4, 7, 10, 13][k]} data-steps={k} />;
            })}
          </g>
          {parts.length > 0 && <path className="hop hop-b" strokeWidth={3} d={parts.map((s) => `M${s.map((p) => at(p).map((v) => Math.round(v * 10) / 10).join(" ")).join("L")}`).join("")} />}
          {path.filter(inside).map((p, i) => (
            <circle key={i} cx={at(p)[0]} cy={at(p)[1]} r={6} className="dot-b" />
          ))}
          <Grip svg={svg} x={gx} y={gy} now={x} min={-W} max={W} says={say(point)} kind="a" label="The point" move={(px, py) => put(Math.round(px / S - W - 0.5), Math.round(H + 0.5 - py / S))} nudge={(d, up) => (up ? put(x, y + d) : put(x + d, y))} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as CSSProperties}>
          <Whole r={r} y={point} />
          {Math.abs(det(r)) !== 1 && <p className="lab">The smallest points are missed. The others can be reached in one step, in two, and the largest in three or more.</p>}
        </div>
      </div>
    </>
  );
}
