"use client";

import { Fragment, useRef, type ReactNode } from "react";
import { Choose, Grip, Scrub, kept } from "../kit";
import { clamp, dec } from "../numbers";
import { Arrow, Axes, Board, OwnSquare, plane } from "../ana-plane/parts";
import { apply, exp, num, same, size, times, trace, type Four, type Pair } from "../ana-plane/two";
import { kept as keeps, kinds } from "./laws";

const GIVEN: { name: string; A: Four }[] = [
  { name: "the ball", A: [0, 1, 0, 0] },
  { name: "the ball with an eigenvalue", A: [-0.5, 1, 0, -0.5] },
  { name: "the carousel", A: [0, -1, 1, 0] },
  { name: "the two rooms", A: [-2, 1, 1, -2] },
];
/** The reader's own law u′ = Au, with a place to begin at. */
const own = kept({ A: GIVEN[1].A, from: [-1.5, 1.5] as Pair, t: 1 });
const FIELD = [-2, -1, 0, 1, 2].flatMap((y) => [-2, -1, 0, 1, 2].map((x): Pair => [x, y]));
const BOX: Pair[] = [[0, 0], [1, 0], [1, 1], [0, 1]];

/** tᵏ e^(lt), and what stands behind it. */
const E = ({ l, t = false, then }: { l: number; t?: boolean; then?: string }): ReactNode => {
  const rate = Math.abs(l) < 1e-9 ? null : `${Math.abs(l - 1) < 1e-9 ? "" : Math.abs(l + 1) < 1e-9 ? "−" : num(l)}t`;
  return (
    <span style={{ whiteSpace: "nowrap" }}>
      {t && <i>t</i>}
      {t && rate && " "}
      {rate && (
        <>
          <i>e</i>
          <sup>{rate}</sup>
        </>
      )}
      {then ? `${rate ? " " : ""}${then}` : !t && !rate && "1"}
    </span>
  );
};

/** One start in the field of a law (`one`), or a whole square of starts (`cloud`). */
export default function OwnLaw({ show = "one" }: { show?: "one" | "cloud" }) {
  const { A, from, t } = own.use();
  const box = useRef<SVGSVGElement>(null);
  const cloud = show === "cloud";
  const p = plane(230, 200, 72);
  const k = kinds(A);
  const still = size(A) === 0;
  const at = (z: Pair, s: number) => apply(exp(times(s, A)), z);
  const path: Pair[] = [];
  for (let s = 0; s <= 12 && !cloud; s += 0.04) {
    const z = at(from, s);
    path.push(z);
    if (Math.hypot(...z) > 6) break;
  }
  const line = keeps(A, from);
  const zero = size(from) === 0;
  const angle = k.kind === "turn" ? (Math.abs(k.b - 1) < 1e-9 ? "t" : `${num(k.b)}t`) : "";
  const kindsOf: ReactNode[] =
    k.kind === "two" ? [<E key={1} l={k.l} />, <E key={2} l={k.m} />] : k.kind === "scalar" ? [<E key={1} l={k.l} />] : k.kind === "late" ? [<E key={1} l={k.l} />, <E key={2} l={k.l} t />] : [<E key={1} l={k.a} then={`cos ${angle}`} />, <E key={2} l={k.a} then={`sin ${angle}`} />];
  const [vx, vy] = apply(A, from);
  const mine = Math.abs(from[0]) > Math.abs(from[1]) ? vx / from[0] : vy / from[1];
  const f = Math.exp(t * trace(A));
  const [x, y] = p.at(from);
  const go = (u: number, v: number) => own.set({ from: [clamp(Math.round(u * 2) / 2, -2.5, 2.5), clamp(Math.round(v * 2) / 2, -2.5, 2.5)] });
  const longest = Math.max(size(A), 1);
  return (
    <>
      <p>{cloud ? "Your law again. Now a whole square of starts moves by it. Let time pass." : "Your own law. The arrows show Au, and the brown point is where you begin."}</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => same(g.A, A))} on={(i) => own.set({ A: GIVEN[i].A })} label="A law to begin with" />
      <div className="duo">
        <Board box={box} label={cloud ? `The square after the time ${num(t)}` : `The solution that begins at (${num(from[0])}, ${num(from[1])})`} over={!cloud && <Grip svg={box} x={x} y={y} now={from[0]} min={-2.5} max={2.5} says={`(${num(from[0])}, ${num(from[1])})`} kind="b" label="Where you begin" move={(u, v) => go(...p.back(u, v))} nudge={(d, up) => (up ? go(from[0], from[1] + d / 2) : go(from[0] + d / 2, from[1]))} />}>
          <Axes p={p} />
          {FIELD.map((z) => {
            const [u, v] = apply(A, z);
            return <Arrow key={z.join(" ")} p={p} from={z} to={[z[0] + (0.25 * u) / longest, z[1] + (0.25 * v) / longest]} kind="c" />;
          })}
          {cloud ? (
            <>
              <path className="pl-fill pl-fill--none" d={`${p.path(BOX)}Z`} />
              <path className="pl-fill" d={`${p.path(BOX.map((z) => at(z, t)))}Z`} />
            </>
          ) : (
            path.length > 1 && <path className="pl-line pl-line--a" d={p.path(path)} />
          )}
        </Board>
        <div className="duo__say" aria-live="polite" style={{ "--say": "17em" } as React.CSSProperties}>
          <p>
            <i>A</i> = <OwnSquare of={A} on={(M) => own.set({ A: M })} min={-3} max={3} step={0.5} show={(v) => num(v, 1)} name="A" />
          </p>
          {cloud ? (
            <>
              <p>
                <i>t</i> = <Scrub value={t} min={0} max={2} step={0.1} label="The time t" show={(v) => dec(v, 1)} on={(v) => own.set({ t: Math.round(v * 10) / 10 })} />
              </p>
              <p className="big">The square has the area {f > 1000 ? Math.round(f) : num(f, 3)}.</p>
              <p>
                {Math.abs(trace(A)) < 1e-9
                  ? `The trace is 0. So the area stays 1${still ? ", for nothing moves" : ", whatever the shape does"}.`
                  : `The trace is ${num(trace(A))}. So every area, wherever it lies, ${trace(A) > 0 ? "grows" : "shrinks"} at the rate ${num(Math.abs(trace(A)))}, and nobody had to solve the law to know this.`}
              </p>
            </>
          ) : (
            <>
              <p className="big">
                What can occur: {kindsOf.map((o, i) => <Fragment key={i}>{i > 0 && " and "}{o}</Fragment>)}.
              </p>
              <p>
                {zero
                  ? "You begin at 0, and there you stay."
                  : still
                    ? "Nothing moves."
                    : k.kind === "turn"
                      ? `The eigenvalues are ${num(k.a)} ± ${num(k.b)}i. No real start lies on a line of eigenvectors, so every one of them goes round${Math.abs(k.a) < 1e-9 ? " and comes back" : k.a < 0 ? " and dies out" : " and grows"}.`
                      : k.kind === "scalar"
                        ? `A is the number ${num(k.l)}, and every start is an eigenvector.`
                        : line
                          ? <>You begin at an eigenvector. So only <E l={mine} /> occurs, and you stay on one line. Move a little aside.</>
                          : k.kind === "late"
                            ? <>There is one eigenvalue only, {num(k.l)}, and one line of eigenvectors. You are not on it, and there the factor <i>t</i> comes in.</>
                            : <>The eigenvalues are {num(k.l)} and {num(k.m)}. Your start is a sum of two eigenvectors, and in the long run <E l={k.l} /> wins.</>}
              </p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
