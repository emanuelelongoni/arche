"use client";

import { useRef } from "react";
import { Choose, Grip, kept } from "../kit";
import { clamp, dec } from "../numbers";
import { about, angleSaid, digits, eigen, eigenvector, everyCross, longest, products, send, singular, unit, type Map2, type Vec } from "./plane";
import "./own-map.css";

const GIVEN: { name: string; m: Map2 }[] = [
  { name: "a pull and a push", m: { a: 1.6, b: 0.9, c: 0.3, d: 1.1 } },
  { name: "a shear", m: { a: 1, b: 1.5, c: 0, d: 1 } },
  { name: "a symmetric one", m: { a: 1.5, b: 0.6, c: 0.6, d: 0.6 } },
  { name: "a quarter turn", m: { a: 0, b: -1, c: 1, d: 0 } },
];
/** The reader's own map, and how far they have turned the cross. */
const own = kept({ ...GIVEN[0].m, at: 70 });
const S = 100;
const [CX, CY] = [230, 190];
const P = ([x, y]: Vec) => `${(CX + x * S).toFixed(1)} ${(CY - y * S).toFixed(1)}`;
const ROUND = Array.from({ length: 121 }, (_, i) => unit(i * 3));

const Arm = ({ v, kind }: { v: Vec; kind: "a" | "b" }) => (
  <>
    <path className={`hop hop-${kind}`} d={`M${P([-v[0], -v[1]])}L${P(v)}`} />
    <circle cx={CX + v[0] * S} cy={CY - v[1] * S} r={5} className={`dot-${kind}`} />
  </>
);
/** The line of an eigenvector, across the whole picture. */
const Line = ({ v }: { v: Vec }) => <path className="goal" strokeDasharray="7 6" d={`M${P([-2.3 * v[0], -2.3 * v[1]])}L${P([2.3 * v[0], 2.3 * v[1]])}`} />;

/** The reader's own linear map, in three parts of the text: the cross that is turned (`turn`), the longest image (`longest`), and the eigenvalues beside it (`eigen`). */
export default function OwnMap({ show = "turn" }: { show?: "turn" | "longest" | "eigen" }) {
  const { at, ...m } = own.use();
  const [before, after] = [useRef<SVGSVGElement>(null), useRef<SVGSVGElement>(null)];
  const exact = longest(m);
  const [v, w] = [unit(at), unit(at + 90)];
  const [x, y] = [send(m, v), send(m, w)];
  const [s1, s2] = singular(m);
  const [lx, ly] = [Math.hypot(...x), Math.hypot(...y)];
  const none = lx < 1e-9 || ly < 1e-9;
  /** A right angle after the pull too, and not only nearly: the images are perpendicular at the exact place alone, or in every position. */
  const square = none || everyCross(m) || Math.abs(at - exact - 90 * Math.round((at - exact) / 90)) < 1e-6;
  const angle = square ? "90°" : angleSaid(m, x, y);
  /** The place of the cross in words. At the exact place it is only near a whole number of degrees. */
  const place = Number.isInteger(at) ? `${dec(at, 0)} degrees` : `about ${dec(at, 0)} degrees${square && !none && !everyCross(m) ? ", exactly where the images are perpendicular" : ""}`;
  /** Whole degrees, but the exact place where there is a right angle after the pull too. */
  const turn = (to: number) => {
    const near = Math.round((to - exact) / 90) * 90 + exact;
    own.set({ at: Math.abs(to - near) < 0.75 ? near : Math.round(to) });
  };
  const corner = (one: "a" | "b", two: "c" | "d") => {
    const set = (p: number, q: number) => own.set({ [one]: clamp(Math.round(p * 10) / 10, -1.8, 1.8), [two]: clamp(Math.round(q * 10) / 10, -1.8, 1.8) });
    return {
      x: CX + m[one] * S,
      y: CY - m[two] * S,
      now: m[one],
      min: -1.8,
      max: 1.8,
      says: `${dec(m[one], 1)} and ${dec(m[two], 1)}`,
      move: (px: number, py: number) => set((px - CX) / S, (CY - py) / S),
      nudge: (d: number, upright: boolean) => (upright ? set(m[one], m[two] + d / 10) : set(m[one] + d / 10, m[two])),
    };
  };
  const l = eigen(m);
  const lines = l.flatMap((e) => eigenvector(m, e) ?? []).length ? l.map((e) => eigenvector(m, e)!) : [];
  const { p, q, r } = products(m);
  const matrix = (e: number[]) => (
    <span className="mat">
      {e.map((n, i) => (
        <span key={i}>{dec(n, e.some((k) => Math.abs(k * 10 - Math.round(k * 10)) > 1e-9) ? 2 : 1)}</span>
      ))}
    </span>
  );
  return (
    <>
      <p>
        {show === "turn" ? "Turn the cross on the left. On the right, pull the sheet: the two large points say where the map sends (1, 0) and (0, 1). Or begin with" : "This is still your map. You may change it here as well."}
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => (Object.keys(g.m) as (keyof Map2)[]).every((k) => g.m[k] === m[k]))} on={(i) => own.set(GIVEN[i].m)} label="A map to begin with" />
      <div className="duo duo--even">
        <svg ref={before} viewBox="0 0 460 400" className="art art--square" role="group" aria-label={`Before: a cross, turned by ${place}`}>
          <path className="rim" d={`M${ROUND.map(P).join("L")}`} />
          {show === "eigen" && lines.map((e, i) => <Line key={i} v={e} />)}
          <Arm v={v} kind="a" />
          <Arm v={w} kind="b" />
          <Grip svg={before} x={CX + v[0] * S} y={CY - v[1] * S} now={Math.round(at)} says={place} kind="a" label="Turn the cross" move={(px, py) => turn((Math.atan2(CY - py, px - CX) * 180) / Math.PI)} nudge={(d) => turn(Math.round(at) + d * 2)} />
          <text x={CX} y={390}>
            before
          </text>
        </svg>
        <svg ref={after} viewBox="0 0 460 400" className="art art--square" role="group" aria-label={`After: the images of its arms have the lengths ${about(lx, ly)}${digits(lx)} and ${digits(ly)}`}>
          <path className="rim" d={`M${ROUND.map((u) => P(send(m, u))).join("L")}`} />
          {show === "eigen" && lines.map((e, i) => <Line key={i} v={e} />)}
          <Arm v={x} kind="a" />
          <Arm v={y} kind="b" />
          <Grip svg={after} {...corner("a", "c")} kind="a" label="The image of (1, 0)" />
          <Grip svg={after} {...corner("b", "d")} kind="b" label="The image of (0, 1)" />
          <text x={CX} y={390}>
            after
          </text>
        </svg>
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": show === "turn" ? "5em" : "8em" } as React.CSSProperties}>
        {show === "turn" ? (
          <p className="big">{none ? "One of the images is 0, and we call it perpendicular to every vector." : everyCross(m) ? "Your map keeps every right angle. Any cross will do." : square ? "A right angle before and after." : `90° before. Afterwards ${angle}.`}</p>
        ) : show === "longest" ? (
          <>
            <p className="big">
              The two images have the lengths {about(lx, ly)}
              {digits(lx)} and {digits(ly)}.
            </p>
            <p>{square ? `They are perpendicular, and one of them is as long as an image can be: σ₁ ${about(s1) ? "≈" : "="} ${digits(s1)}, and σ₂ ${about(s2) ? "≈" : "="} ${digits(s2)}.` : `The angle between them is ${angle}. So neither is the longest image. Turn the cross, and look for a longer one.`}</p>
            <p>
              With the numbers: <i>A</i> = {matrix([m.a, m.b, m.c, m.d])} and <i>A</i>ᵀ<i>A</i> = {matrix([p, q, q, r])}. The eigenvalues of <i>A</i>ᵀ<i>A</i> are {about(s1 * s1, s2 * s2)}
              {digits(s1 * s1)} and {digits(s2 * s2)}, the squares.
            </p>
          </>
        ) : (
          <>
            <p className="big">
              {l.length ? `The eigenvalues are ${about(...l)}${digits(l[0])} and ${digits(l[1])}.` : "There are no real eigenvalues. The map sends no line through 0 into itself."} The singular values are {about(s1, s2)}
              {digits(s1)} and {digits(s2)}.
            </p>
            <p>
              {!l.length
                ? `The two eigenvalues are complex, and both have the absolute value ${about(Math.sqrt(m.a * m.d - m.b * m.c))}${digits(Math.sqrt(m.a * m.d - m.b * m.c))}.`
                : !lines.length
                  ? `The map sends every line through 0 into itself, for every vector goes to ${dec(m.a, 1)} times itself.`
                  : Math.abs(m.b - m.c) < 1e-9
                    ? `Your matrix is symmetric. The map sends each broken line into itself, and the two lines are perpendicular. ${everyCross(m) ? "The two singular values are equal, so every vector of length 1 has a longest image." : "The longest images lie on one of them."}`
                    : "The map sends each broken line into itself. The longest images need not lie on one of them."}{" "}
              The product is {dec(Math.abs(m.a * m.d - m.b * m.c))} for the singular values and for the absolute values of the eigenvalues.
            </p>
          </>
        )}
      </div>
      {show !== "eigen" && (
        <p className="hands__acts">
          <button type="button" className="drill__link" onClick={() => own.set({ at: exact })}>
            Turn the cross to the right place
          </button>
        </p>
      )}
    </>
  );
}
