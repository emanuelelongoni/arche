"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { Said, round } from "../ana-shared/plot";
import { dec } from "../numbers";
import { allWords, from } from "./walk";

const DIGITS = allWords(8);
const X = (v: number) => 20 + 420 * v;

/** Choose a word. The number that contains all words visits its interval, and here is when. */
export default function Words() {
  const [m, setM] = useState(3);
  const [k, setK] = useState(5);
  const i = Math.min(k, 2 ** m - 1);
  const word = i.toString(2).padStart(m, "0");
  const n = DIGITS.indexOf(word);
  const again = DIGITS.indexOf(word, n + 1);
  const start = Math.max(0, n - 9);
  const orbit = Array.from({ length: n + 1 }, (_, j) => from(DIGITS, j));
  const [a, b] = [i / 2 ** m, (i + 1) / 2 ** m];
  return (
    <>
      <p>
        Take a word of <Scrub value={m} min={1} max={6} px={26} label="The number of digits" on={setM} /> digits, the one with the number <Scrub value={i} min={0} max={2 ** m - 1} px={Math.max(4, 120 / 2 ** m)} label="Which word" on={setK} />.
      </p>
      <svg viewBox="0 0 460 150" className="art" role="img" aria-label={`The interval of the word ${word}, and the places of the number from step ${Math.max(0, n - 59)} to step ${n}, when it is there`}>
        <rect className="rl-wash--b" x={round(X(a))} y={34} width={round(X(b) - X(a))} height={62} />
        <path className="axis" d={`M${X(0)} 96H${X(1)}M${X(0)} 90v12M${X(1)} 90v12`} />
        <text x={X(0)} y={124} textAnchor="middle" style={{ fontSize: 13 }}>0</text>
        <text x={X(1)} y={124} textAnchor="middle" style={{ fontSize: 13 }}>1</text>
        {orbit.slice(-60).map((v, j, all) => (
          <circle key={j} className={j === all.length - 1 ? "rl-dot--b" : "rl-dot--a"} cx={round(X(v))} cy={j === all.length - 1 ? 62 : 96} r={j === all.length - 1 ? 7 : 3} />
        ))}
      </svg>
      <Said tall="11em">
        <p className="big">
          {word} stands at the front after {n === 1 ? "1 step" : `${n} steps`}.
        </p>
        <p style={{ overflowWrap: "anywhere" }}>
          {start > 0 ? "… " : "0."}
          {DIGITS.slice(start, n)}
          <strong style={{ textDecoration: "underline" }}>{word}</strong>
          {DIGITS.slice(n + m, n + m + 14)} …
        </p>
        <p>
          Then the number is about {dec(orbit[n], 6)}, in the interval from {dec(a, 6)} up to, but without, {dec(b, 6)}. The next time is at step {again}, {again - n} {again - n === 1 ? "step" : "steps"} later.{n > 59 && ` The picture shows only the last 60 places, from step ${n - 59} on.`}
        </p>
        <p>Which word of four digits has to wait longest?</p>
      </Said>
    </>
  );
}
