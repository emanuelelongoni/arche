"use client";

import { Choose, Scrub, kept } from "../kit";
import { dec } from "../numbers";
import { say } from "../lin-det/parts";
import { guess } from "./table";
import "./own-questions.css";

const SHAPES: { name: string; of: number[] }[] = [
  { name: "falling quickly", of: Array.from({ length: 20 }, (_, i) => 10 * 0.6 ** i) },
  { name: "rank 4 and noise", of: Array.from({ length: 20 }, (_, i) => (i < 4 ? 10 - i : 1)) },
  { name: "falling slowly", of: Array.from({ length: 20 }, (_, i) => 10 / Math.sqrt(i + 1)) },
  { name: "rank 4 exactly", of: Array.from({ length: 20 }, (_, i) => (i < 4 ? 10 - i : 0)) },
];
const K = 4;
const MANY = 40;
/** The kind of table, the number of questions, and how often the reader has drawn anew. */
const own = kept({ shape: 1, l: 6, draw: 0 });

/** A table in the box of which the reader knows how its singular values fall, and random questions put to it. */
export default function OwnQuestions() {
  const { shape, l, draw } = own.use();
  const { of } = SHAPES[shape];
  const best = of.slice(K).reduce((s, x) => s + x * x, 0);
  const all = Array.from({ length: MANY }, (_, i) => guess(of, l, draw * MANY + i + 1));
  const mean = all.reduce((s, x) => s + x, 0) / MANY;
  const extra = l - K;
  const factor = extra >= 2 ? 1 + K / (extra - 1) : null;
  const zero = best < 1e-9;
  const top = zero ? 1 : best * 6;
  const place = (x: number) => Math.round((20 + (Math.min(x, top) / top) * 590) * 10) / 10;
  const worst = Math.max(...all);
  return (
    <>
      <p>A table with 20 rows and 20 columns is in the box. Choose how its singular values fall:</p>
      <Choose names={SHAPES.map((s) => s.name)} at={shape} on={(shape) => own.set({ shape })} label="How the singular values fall" />
      <p>
        Put in <Scrub value={l} min={1} max={12} px={18} label="Number of questions" on={(l) => own.set({ l })} /> random vector{l === 1 ? "" : "s"}. Each point is one such try, and its place the sum of the squares of the error.{" "}
        <button type="button" className="drill__link" onClick={() => own.set({ draw: draw + 1 })}>
          {MANY} new tries
        </button>
      </p>
      <svg viewBox="0 0 640 150" className="art tries" role="img" aria-label={`The errors of ${MANY} tries, on average ${dec(mean)}`}>
        <path className="axis" d="M20 112H630" />
        {all.map((x, i) => (
          <circle key={i} className="tries__one" cx={place(x)} cy={100 - ((i * 37) % 60)} r={4} />
        ))}
        {!zero && <path className="tries__best" d={`M${place(best)} 24V120`} />}
        <path className="tries__mean" d={`M${place(mean)} 24V120`} />
        {!zero && Math.abs(place(best) - place(mean)) > 0 && (
          <text x={place(best)} y={142} className="cap">
            best
          </text>
        )}
        {place(mean) < 600 && (
          <text x={place(mean)} y={16} className="cap">
            average
          </text>
        )}
      </svg>
      <div aria-live="polite" className="pics__say">
        <p className="big">{zero ? (l < K ? "Too few questions for rank 4." : "No error, in any of the tries.") : `The average error is ${dec(mean / best)} times that of the best rank 4.`}</p>
        <p>
          {zero
            ? l < K
              ? `The answers span at most ${l} dimension${l > 1 ? "s" : ""}, and the image has four.`
              : say("Four random answers span the image, and more questions add nothing. That a try fails has the probability 0.")
            : factor
              ? `With k = 4 and ${extra} vectors more the theorem allows ${dec(factor)} on average, for every table. In your tries the worst one has ${dec(worst / best)}.`
              : l > K
                ? "The theorem needs at least two vectors more than four. With one more it says nothing."
                : l === K
                  ? "With exactly four vectors the theorem says nothing. Some tries go very wrong."
                  : `With ${l} vector${l > 1 ? "s" : ""} one gets a space of dimension ${l} at most, and it is compared here with the best one of dimension four.`}
          {!zero && mean < best - 1e-9 ? " It can be better than the best rank 4, because the space has more than four dimensions." : ""}
        </p>
      </div>
    </>
  );
}
