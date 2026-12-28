"use client";

import { useRef, useState } from "react";
import { Choose, Grip, Scrub } from "../kit";
import { clamp, dec } from "../numbers";
import { Say, graph, round } from "../prob-shared/parts";
import { LAWS, highest, hill, top } from "./laws";

/** For each law the data: how many observations, and the least and greatest sum that can be chosen. */
const DATA = [
  { n: 10, from: 0, to: 10, sum: 7, eta: -1, says: (s: number) => `${s} heads in ten tosses` },
  { n: 4, from: 0, to: 20, sum: 8, eta: -1, says: (s: number) => `${s} calls in four hours` },
  { n: 3, from: 3, to: 30, sum: 12, eta: -0.9, says: (s: number) => `${s} months for three lamps together` },
];
const BEFORE = ["The coin shows", "The telephone rings", "The lamps burn for"];
const AFTER = [(s: number) => `${s === 1 ? "time" : "times"} heads in ten tosses`, (s: number) => `${s === 1 ? "time" : "times"} in four hours`, () => "months, the three together"];
const LETTER = ["θ", "λ", "m"];

/** The hill over the natural parameter: the reader chooses the data and walks on it. */
export default function OwnLaw() {
  const svg = useRef<SVGSVGElement>(null);
  const [which, choose] = useState(0);
  const [sum, put] = useState(DATA[0].sum);
  const [eta, walk] = useState(DATA[0].eta);
  const [law, data] = [LAWS[which], DATA[which]];
  const average = sum / data.n;
  const [best, peak, mean] = [top(law, average), highest(law, average), law.mean(eta)];
  const X = (e: number) => 30 + ((e - law.from) / (law.to - law.from)) * 540;
  const f = (e: number) => hill(law, average, e);
  // Far below the top the picture is pressed together, so that the place where one stands stays in it.
  const unit = Math.min(130, 247 / Math.max(peak - f(eta), 1e-9));
  const Y = (h: number) => 60 + (peak - h) * unit;
  const go = (e: number) => walk(clamp(e, law.from, law.to));
  const steep = average - mean;
  const at = best !== null && Math.abs(eta - best) < 1e-9;
  const near = !at && Math.abs(steep) < 0.004;
  const [x, y] = [X(eta), Y(f(eta))];
  // The tangent, as long as fits.
  const tilt = -(steep * unit * (law.to - law.from)) / 540;
  const half = 85 / Math.hypot(1, tilt);
  return (
    <>
      <Choose
        names={LAWS.map((l) => l.name)}
        at={which}
        on={(i) => {
          choose(i);
          put(DATA[i].sum);
          walk(DATA[i].eta);
        }}
        label="Which law"
      />
      <p>
        {BEFORE[which]} <Scrub value={sum} min={data.from} max={data.to} px={18} label={data.says(sum)} on={put} /> {AFTER[which](sum)}. Walk on the hill.
      </p>
      <div className="duo">
        <svg ref={svg} viewBox="0 0 600 370" className="art" role="group" aria-label="The logarithm of the product of the chances or densities, divided by the number of observations, up to a constant, above η">
          <path className="axis" d="M30 322H570" />
          <text x={570} y={358} className="sym">
            η
          </text>
          <path className="pb-line pb-line--pale" style={{ strokeWidth: 4 }} d={graph(f, law.from, law.to, X, Y, peak - 253 / unit, peak + 1, 200)} />
          {best === null && <path className="guide" d={`M30 ${Y(peak)}H570`} />}
          <path className="pb-line pb-line--other" d={`M${round(x - half)} ${round(y - half * tilt)}L${round(x + half)} ${round(y + half * tilt)}`} />
          <Grip svg={svg} x={round(x)} y={round(y)} now={round(eta * 100) / 100} min={law.from} max={law.to} says={`eta ${dec(eta)}, mean ${dec(mean)}`} kind="a" label="Where you stand on the hill" move={(px) => go(law.from + ((px - 30) / 540) * (law.to - law.from))} nudge={(d) => go(eta + (d * (law.to - law.from)) / 60)} />
        </svg>
        <div>
          <Say tall={9.2} narrow={10.7}>
            <p className="big">
              Average {dec(average)}, mean of this law {dec(mean)}.
            </p>
            <p>
              Here <i>η</i> is {dec(eta)}, and <i>{LETTER[which]}</i> is {dec(mean)}.{" "}
              {best === null
                ? `The hill rises ${average ? "to the right" : "to the left"} for ever. The mean comes nearer to ${dec(average, 0)}, and no law of the family has it.`
                : at
                  ? "This is the top: the two agree."
                  : near
                    ? `You are very near the top. It lies a little to the ${steep > 0 ? "right" : "left"}.`
                    : steep > 0
                      ? "The mean is below your average, so the hill still rises to the right."
                      : "The mean is above your average, so the top lies to the left."}
            </p>
          </Say>
          <p className="hands__acts">
            <button type="button" className="btn btn--primary" disabled={best === null} onClick={() => best !== null && go(best)}>
              Go to the top
            </button>
          </p>
        </div>
      </div>
    </>
  );
}
