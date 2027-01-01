"use client";

import { useState } from "react";
import { Scrub, signed } from "../kit";
import "../lin-wedge/wedge.css";

const MOVES = ["rock", "scissors", "paper"];
const STAKES = ["rock against scissors", "scissors against paper", "paper against rock"];

/** The reader mixes three moves and watches what each reply gains. */
export default function Stakes() {
  const [s, stake] = useState([5, 2, 3]);
  const [x, mix] = useState([1, 1, 1]);
  const all = x[0] + x[1] + x[2];
  const [r, c, p] = s;
  // what the three replies gain in x[0] + x[1] + x[2] rounds
  const gain = [r * x[1] - p * x[2], c * x[2] - r * x[0], p * x[0] - c * x[1]];
  const put = (v: number[], on: (v: number[]) => void, i: number) => (n: number) => on(v.map((o, j) => (j === i ? n : o)));
  const fair = all > 0 && gain.every((g) => g === 0);
  return (
    <>
      <div className="lw-row">{s.map((v, i) => <div key={i}>{STAKES[i]}: <Scrub value={v} min={0} max={9} label={`The stake for ${STAKES[i]}`} on={put(s, stake, i)} /></div>)}</div>
      <p>In {all} rounds I play {x.map((v, i) => <span key={i}>{["", ", ", " and "][i]}<Scrub value={v} min={0} max={9} label={`How often I play ${MOVES[i]}`} on={put(x, mix, i)} /> times {MOVES[i]}</span>)}.</p>
      <div aria-live="polite">
        <p>An opponent who always plays {MOVES.map((m, i) => <span key={m}>{["", ", ", ", "][i]}{m} gains {signed(gain[i])}</span>)}.</p>
        <p className="big">{fair ? "Each constant reply gains 0 in total." : all ? "Not every constant reply gains 0." : "Choose a mixture."}</p>
      </div>
      <p>Pull the numbers of rounds until all three gains are 0. Then change the stakes.</p>
    </>
  );
}
