"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { dec } from "../numbers";
import { Say, about, round } from "../prob-shared/parts";
import { F, farthest, observe, type Law } from "./stairs";

const LAWS: Law[] = ["even", "die"];
const START: Record<Law, number[]> = { even: [0.07, 0.16, 0.22, 0.29, 0.31, 0.38, 0.46, 0.71, 0.78, 0.94], die: [2, 2, 3, 3, 3, 4, 5, 5, 6, 6] };
const MOST = 2000;

/** The staircase of the reader's own observations, and the place where it is farthest from the curve. */
export default function OwnStairs() {
  const [law, choose] = useState<Law>("even");
  const [{ all, was }, put] = useState<{ all: number[]; was: number | null }>({ all: START.even, was: null });
  const [low, high] = law === "even" ? [-0.08, 1.08] : [0.2, 6.8];
  const X = (t: number) => 40 + ((t - low) / (high - low)) * 530;
  const Y = (p: number) => 270 - p * 235;
  const n = all.length;
  const far = farthest(law, all);
  const more = (k: number) => put({ all: [...all, ...Array.from({ length: Math.min(k, MOST - n) }, () => observe(law))], was: far.d });
  const x = [...all].sort((a, b) => a - b);
  const stairs = x.reduce((d, v, i) => (x[i + 1] === v ? d : `${d}H${round(X(v))}V${round(Y((i + 1) / n))}`), `M${X(low)} ${Y(0)}`) + `H${round(X(high))}`;
  const share = (far.below ? x.filter((v) => v < far.at) : x.filter((v) => v <= far.at)).length / n;
  return (
    <>
      <Choose
        names={["spread evenly from 0 to 1", "a fair die"]}
        at={LAWS.indexOf(law)}
        on={(i) => {
          choose(LAWS[i]);
          put({ all: START[LAWS[i]], was: null });
        }}
        label="The true law"
      />
      <div className="duo">
        <svg viewBox="0 0 600 320" className="art" role="img" aria-label={`${n} observations, supremum of the distances ${dec(far.d, 3)}`}>
          <path className="axis" d="M34 270H576" />
          <path className="pb-line pb-line--other" d={law === "even" ? `M${X(low)} ${Y(0)}H${X(0)}L${X(1)} ${Y(1)}H${X(high)}` : `M${X(low)} ${Y(0)}${[1, 2, 3, 4, 5, 6].map((k) => `H${round(X(k))}V${round(Y(k / 6))}`).join("")}H${X(high)}`} />
          <path className="pb-line" style={{ strokeWidth: n > 200 ? 2 : 3 }} d={stairs} />
          {far.d > 0 && <path className="goal" style={{ strokeWidth: 3 }} d={`M${round(X(far.at))} ${round(Y(F(law, far.at)))}V${round(Y(share))}`} />}
          {(law === "even" ? [0, 0.5, 1] : [1, 2, 3, 4, 5, 6]).map((t) => (
            <text key={t} x={X(t)} y={308}>
              {t}
            </text>
          ))}
        </svg>
        <div>
          <Say tall={16.9} narrow={23.2}>
            <p className="big">
              {n} observations: the supremum of the distances is {about(far.d, 3)}.
            </p>
            <p>
              {far.below ? (
                <>
                  The distance comes near it from the left, as <i>t</i> tends to {about(far.at, 2)}. Just to the left the share of the observations is {about(share, 3)}, and the chance tends to {about(F(law, far.at), 3)}.
                </>
              ) : (
                <>
                  It is reached at {about(far.at, law === "even" ? 2 : 0)}, where the share of the observations is {about(share, 3)} and the chance is {about(F(law, far.at), 3)}.
                </>
              )}{" "}
              {was === null ? "" : far.d > was + 5e-4 ? `Before it was ${about(was, 3)}. More observations can also bring bad luck, and the theorem speaks only about the end.` : `Before it was ${about(was, 3)}.`}
              {n >= MOST ? " Here the drawing ends." : ""}
            </p>
          </Say>
          <p className="hands__acts">
            <button type="button" className="btn btn--primary" disabled={n >= MOST} onClick={() => more(10)}>
              Ten more
            </button>
            <button type="button" className="btn" disabled={n >= MOST} onClick={() => more(200)}>
              {n > MOST - 200 && n < MOST ? `${MOST - n} more` : "Two hundred more"}
            </button>
            <button type="button" className="btn" onClick={() => put({ all: Array.from({ length: 10 }, () => observe(law)), was: null })}>
              Begin again
            </button>
          </p>
        </div>
      </div>
    </>
  );
}
