"use client";

import { Rozha_One } from "next/font/google";
import { useState, type FormEvent } from "react";
import { codeOf, pairOf } from "../../lib/days/pair";
import { Stage, type PostProps } from "./Stage";

const display = Rozha_One({ weight: "400", subsets: ["latin"], variable: "--day-display", preload: false });
const SIZE = 8;
const MOST = 1e12;
export default function Pair({ post }: PostProps) {
  const [text, setText] = useState("");
  const [told, setTold] = useState<{ code: number; pair: [number, number] } | "unfit" | "large" | null>(null);
  const [how, setHow] = useState(false);
  const answer = (e: FormEvent) => {
    e.preventDefault();
    const code = /^\s*\d+\s*$/.test(text) ? Number(text) : NaN;
    if (!(code <= MOST)) return setTold(code > MOST ? "large" : "unfit");
    setTold({ code, pair: pairOf(code) });
    setHow(false);
  };
  const known = told && typeof told === "object" ? told : null;
  const seen = known && known.pair[0] < SIZE && known.pair[1] < SIZE ? known.code : -1;
  const at = (i: number) => 50 + i * 100;
  return (
    <Stage
      post={post}
      className={display.variable}
      art={
        <div className="bill">
          <svg className="bill__rays" viewBox="-100 -100 200 200" preserveAspectRatio="xMidYMid slice" aria-hidden="true">
            {Array.from({ length: 24 }, (_, i) => (
              <path key={i} d="M0 0L-19 -300H19Z" transform={`rotate(${i * 15})`} fill={i % 2 ? "#7A1B2B" : "#8D2434"} />
            ))}
          </svg>
          <div className="bill__sheet">
            {known && !how ? (
              <p className="bill__pair" role="status">
                <small>You thought of</small>
                <b>{known.pair[0]}</b>
                <i>and</i>
                <b>{known.pair[1]}</b>
                <small>in this order</small>
              </p>
            ) : how ? (
              <svg viewBox="-60 -10 880 880" role="img" aria-label="A square table. To the right the first number, upwards the second. The results count the fields one diagonal after the other, each diagonal from the top left to the bottom right.">
                {Array.from({ length: SIZE }, (_, d) => (
                  <path key={d} d={`M${at(0)} ${at(SIZE - 1 - d)}L${at(d)} ${at(SIZE - 1)}`} stroke="#B98A2E" strokeWidth="3" />
                ))}
                {Array.from({ length: SIZE * SIZE }, (_, k) => {
                  const m = k % SIZE;
                  const n = Math.floor(k / SIZE);
                  const code = codeOf(m, n);
                  return (
                    <g key={k} transform={`translate(${at(m)} ${at(SIZE - 1 - n)})`}>
                      <circle r="34" fill={code === seen ? "#8D2434" : "#F3E6C8"} />
                      <text dy=".35em" textAnchor="middle" fontSize="38" fill={code === seen ? "#F3E6C8" : m + n < SIZE ? "#2A1712" : "#A08C6A"}>
                        {code}
                      </text>
                    </g>
                  );
                })}
                {Array.from({ length: SIZE }, (_, i) => (
                  <g key={i} fontSize="30" fill="#8D2434" textAnchor="middle">
                    <text x={at(i)} y={at(SIZE - 1) + 78}>
                      {i}
                    </text>
                    <text x={-28} y={at(SIZE - 1 - i)} dy=".35em">
                      {i}
                    </text>
                  </g>
                ))}
              </svg>
            ) : (
              <ol className="bill__steps">
                <li>Think of a first and a second number.</li>
                <li>Add them, and square the sum.</li>
                <li>Add three times the first number.</li>
                <li>Add the second number once.</li>
                <li>Take half of it.</li>
              </ol>
            )}
          </div>
        </div>
      }
    >
      <form className="stage__acts" onSubmit={answer}>
        <label>
          Your result{" "}
          <input inputMode="numeric" autoComplete="off" value={text} onChange={(e) => (setText(e.target.value), setTold(null))} />
        </label>
        <button type="submit" className="is-main">
          Name them
        </button>
      </form>
      <p className="stage__told" role="status">
        {told === "unfit" ? "The result is a whole number, 0 or more. Please check it." : told === "large" ? "This page reads results up to a million million. Please take smaller numbers." : how ? "To the right the first number, upwards the second. The results count the fields, one diagonal after the other. So every number stands for one pair, and for no other." : ""}
      </p>
      <div className="stage__acts">
        {(told || how) && (
          <button type="button" onClick={() => (setTold(null), setText(""), setHow(false))}>
            Another pair
          </button>
        )}
        <button type="button" aria-pressed={how} onClick={() => setHow(!how)}>
          {how ? "Put the table away" : "How is it done?"}
        </button>
      </div>
    </Stage>
  );
}
