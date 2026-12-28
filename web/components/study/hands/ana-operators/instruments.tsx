"use client";

import { useRef } from "react";
import { Choose, Scrub, kept } from "../kit";
import { dec } from "../numbers";
import { Board, n1 } from "../ana-plane/parts";
import { num } from "../ana-plane/two";
import { CURVES, added } from "./lengths";

const PART = (
  <span style={{ whiteSpace: "nowrap" }}>
    <i>x</i>
    <sup>
      <i>n</i>
    </sup>
    /<i>n</i>
  </span>
);
const HAIR = 0.02;
const NAMES = ["height at the end", "area", "slope at the end"];
/** The reader's own curve, and what is added to it: c times xⁿ/n. */
const own = kept({ at: 0, c: 2, n: 5 });
const [L, B, W, H] = [40, 330, 380, 260];
const STEPS = [2, 5, 10, 20, 50, 100, 200, 500, 1000];
/** Closer together near 1, where the curve that is added rises. */
const XS = Array.from({ length: 141 }, (_, i) => 1 - (1 - i / 140) ** 2.5);
const line = (f: (x: number) => number) => `M${XS.map((x) => `${n1(L + x * W)} ${n1(B - f(x) * H)}`).join("L")}`;
const many = (v: number) => num(v, 6).slice(0, 8);

/** Three instruments read a curve and a second one close to it (`read`). Which of them has a factor, for two lengths (`near`)? How is the curve made flat at the end (`flat`)? */
export default function Instruments({ show = "read" }: { show?: "read" | "near" | "flat" }) {
  const o = own.use();
  const box = useRef<SVGSVGElement>(null);
  const curve = CURVES[o.at];
  const slope = curve.shows[2];
  const c = show === "flat" ? -slope : o.c;
  const { shows, lengths } = added(c, o.n);
  const other = (x: number) => curve.f(x) + (c * x ** o.n) / o.n;
  const hidden = lengths[0] <= HAIR;
  const nth = <Scrub value={STEPS.indexOf(o.n)} min={0} max={STEPS.length - 1} px={24} label="The exponent n" show={(i) => STEPS[i]} on={(i) => own.set({ n: STEPS[i] })} />;
  return (
    <>
      {show !== "near" && <Choose names={CURVES.map((x) => x.name)} at={o.at} on={(at) => own.set({ at })} label="The curve" />}
      <div className="duo">
        <Board box={box} h={360} label="Your curve, and the one that somebody has put in its place">
          <path className="pl-axes" d={`M${L} 0V360M${L + W} 0V360M0 ${B}H460`} />
          <path d={`${line((x) => curve.f(x) + HAIR)}L${[...XS].reverse().map((x) => `${n1(L + x * W)} ${n1(B - (curve.f(x) - HAIR) * H)}`).join("L")}Z`} fill="var(--moss)" opacity={0.35} />
          <path className="pl-line pl-line--a" d={line(curve.f)} />
          <path className="pl-line pl-line--b" d={line(other)} />
          <text x={L} y={352}>
            0
          </text>
          <text x={L + W} y={352}>
            1
          </text>
        </Board>
        <div className="duo__say" aria-live="polite" style={{ "--say": "16em" } as React.CSSProperties}>
          {show === "flat" ? (
            <>
              <p>
                Your curve has the slope {dec(slope, 0)} at the end. {slope === 0 ? "It ends flat already, and nothing has to be done." : <>Subtract {dec(slope, 0)} · {PART} with <i>n</i> = {nth}.</>}
              </p>
              {slope !== 0 && (
                <>
                  <p className="big">The new curve ends flat, and it is nowhere further than {many(lengths[0])} from yours.</p>
                  <p>{hidden ? "That is within the pale strip. Your curve is beside a solution, and it was no special curve." : "It still leaves the pale strip, which is 0.02 wide on each side. Take a larger n."}</p>
                </>
              )}
            </>
          ) : (
            <>
              <p>
                Somebody adds <Scrub value={o.c} min={-9} max={9} label="How much slope is added" on={(v) => own.set({ c: v })} /> · {PART} to your curve, with <i>n</i> = {nth}.
              </p>
              {show === "read" ? (
                <>
                  <table className="pl-table">
                    <thead>
                      <tr>
                        <th>instrument</th>
                        <th>before</th>
                        <th>after</th>
                      </tr>
                    </thead>
                    <tbody>
                      {NAMES.map((name, i) => (
                        <tr key={name}>
                          <td>{name}</td>
                          <td>{num(curve.shows[i], 3)}</td>
                          <td>{num(curve.shows[i] + shows[i], 3)}</td>
                        </tr>
                      ))}
                    </tbody>
                  </table>
                  <p className="big">{o.c === 0 ? "Nothing has been added." : hidden ? "You do not see it. The third instrument does." : `The curves are up to ${many(lengths[0])} apart.`}</p>
                  <p>{o.c === 0 ? "Add something." : hidden ? "The second curve lies within the pale strip, 0.02 up and down. Now let the slope change by 9, without leaving the strip." : "Make n larger, until the second curve lies within the pale strip."}</p>
                </>
              ) : o.c === 0 ? (
                <p className="big">The curve that is added is 0, and it tells nothing about a factor.</p>
              ) : (
                <>
                  <table className="pl-table">
                    <thead>
                      <tr>
                        <th>change, divided by the length</th>
                        <th>largest height</th>
                        <th>area</th>
                      </tr>
                    </thead>
                    <tbody>
                      {NAMES.map((name, i) => (
                        <tr key={name}>
                          <td>{name}</td>
                          {lengths.map((l, j) => (
                            <td key={j}>{num(Math.abs(shows[i]) / l, 3)}</td>
                          ))}
                        </tr>
                      ))}
                    </tbody>
                  </table>
                  <p>A factor must be at least as large as each number in its column. Make n larger, and see which numbers grow.</p>
                  <p>Now change how much is added. The table does not move: numbers and lengths grow together.</p>
                </>
              )}
            </>
          )}
        </div>
      </div>
    </>
  );
}
