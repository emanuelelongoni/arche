"use client";

import { Fragment } from "react";
import { Choose, Mixed, Scrub, kept } from "../kit";
import { say } from "../lin-det/parts";
import { parts } from "./forms";
import "./own-return.css";

const GIVEN = [
  { name: "a bit of all", y: [2, -1, 0, 1] },
  { name: "only the first half", y: [1, 0, 1, 0] },
  { name: "only the second half", y: [1, 0, -1, 0] },
  { name: "the function 0", y: [0, 0, 0, 0] },
];
const own = kept({ y: GIVEN[0].y });
const SIGNS = ["y", "y′", "y″", "y‴"];
const XS = Array.from({ length: 121 }, (_, i) => i / 15 - 4);

/** A solution of y⁗ = y with the reader's own values at 0, and its two halves. */
export default function OwnReturn() {
  const { y } = own.use();
  const c = parts(y);
  const p = (x: number) => c[0] * Math.exp(x) + c[1] * Math.exp(-x);
  const r = (x: number) => c[2] * Math.cos(x) + c[3] * Math.sin(x);
  const line = (f: (x: number) => number) => `M${XS.map((x) => `${(240 + x * 55).toFixed(1)} ${(150 - Math.max(-40, Math.min(40, f(x))) * 24).toFixed(1)}`).join("L")}`;
  const terms = [<>e<sup>x</sup></>, <>e<sup>−x</sup></>, " cos x", " sin x"].map((t, i) => ({ t, c: c[i] })).filter((t) => t.c);
  return (
    <>
      <p>
        At 0 let{" "}
        {y.map((v, i) => (
          <Fragment key={i}>
            {i > 0 && ", "}
            <i>{SIGNS[i]}</i> = <Scrub value={v} min={-4} max={4} px={18} label={["The value at 0", "The first derivative at 0", "The second derivative at 0", "The third derivative at 0"][i]} on={(n) => own.set({ y: y.map((w, j) => (j === i ? n : w)) })} />
          </Fragment>
        ))}
        . Or take
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.y.join() === y.join())} on={(i) => own.set({ y: GIVEN[i].y })} label="A function to begin with" />
      <div className="duo">
        <svg viewBox="0 0 480 300" className="art" role="img" aria-label="The function y and its two halves p and q">
          <svg x={0} y={0} width={480} height={300} viewBox="0 0 480 300" overflow="hidden">
            <path className="axis" d="M10 150H470M240 6V294" />
            <path className="back__p" d={line(p)} />
            <path className="back__q" d={line(r)} />
            <path className="back__y" d={line((x) => p(x) + r(x))} />
          </svg>
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "16em" } as React.CSSProperties}>
          <p className="big">
            <i>y</i> ={" "}
            {terms.length
              ? terms.map(({ t, c }, i) => (
                  <Fragment key={i}>
                    {i ? (c < 0 ? " − " : " + ") : c < 0 && "−"}
                    {Math.abs(c) !== 1 && <Mixed v={Math.abs(c)} />}
                    {t}
                  </Fragment>
                ))
              : 0}
          </p>
          <p>
            <span className="back__key" /> {say("*y*")} <span className="back__key back__key--p" /> {say("the half *p* with *p*″ = *p*")} <span className="back__key back__key--q" /> {say("the half *q* with *q*″ = −*q*")}
          </p>
          <p>
            <button type="button" className="btn" onClick={() => own.set({ y: [...y.slice(1), y[0]] })}>
              Take the derivative
            </button>
          </p>
          <p>{y.some(Boolean) ? "The four numbers move one place on, and the first becomes the last. After how many steps is your function back?" : "Its derivatives are 0 too."}</p>
        </div>
      </div>
    </>
  );
}
