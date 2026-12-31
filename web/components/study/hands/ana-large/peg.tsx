"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { Said, graph, round } from "../ana-shared/plot";
import { dec } from "../numbers";
import { HANDS, string } from "./near";

const X = (t: number) => 20 + 420 * t;
const Y = (u: number) => 130 - 100 * u;
const W = (w: number) => 400 - 60 * (w - 1);
const N = 4000;

/** A string whose tone is raised by an octave while it sounds. */
export default function Peg() {
  const [i, setI] = useState(0);
  const [n, setN] = useState(6);
  const [p, setP] = useState(0);
  const hand = HANDS[i][1];
  const { way, energy, width } = string(hand, n, (2 * Math.PI * p) / 12, N);
  return (
    <>
      <Choose names={HANDS.map((h) => h[0])} at={i} on={setI} label="How the peg is turned" />
      <p>
        During the turning the clock makes <Scrub value={n} min={1} max={20} px={16} label="The number of swings of the clock" on={setN} /> {n === 1 ? "swing" : "swings"}. At the beginning <Scrub value={p} min={0} max={11} px={22} label="Where in its swing the string begins, in twelfths" show={(v) => `${v}/12`} on={setP} /> of a swing is already over.
      </p>
      <div className="duo">
        <svg viewBox="0 0 460 420" className="art art--square" role="img" aria-label={`The string while the peg is turned. Its energy is multiplied by ${dec(energy, 3)}.`}>
          <path className="axis" d="M20 130H440M20 400H440" />
          <path className="rl-dash" d={graph((t) => hand(t) ** -0.5, X, Y, 0, 1, 200)} />
          <path className="rl-dash" d={graph((t) => -(hand(t) ** -0.5), X, Y, 0, 1, 200)} />
          <path className="rl-a" d={"M" + way.filter((_, j) => j % 5 === 0).map((u, j) => `${round(X((5 * j) / N))} ${round(Y(u))}`).join("L")} />
          <path className="rl-b" d={graph(hand, X, (w) => W(w) - 20, 0, 1, 200)} />
        </svg>
        <Said tall="14em">
          <p className="big">The energy at the end is {dec(energy, 3)} times as large.</p>
          <p>
            The width at the end is {dec(width, 3)}. It was 1 at the beginning, and 1/√2 is about 0.707.
          </p>
          <p>Above, the string, and dashed the width that belongs to a slow and smooth hand. {i === 2 ? "For a jump the rule promises nothing. " : ""}Below, the frequency, compared with the beginning. It goes up from 1 to 2.</p>
          <p>{i === 2 ? "Change where the string begins. Now the moment decides." : n < 3 ? "The hand is fast here. Change where the string begins." : "Change the hand and the beginning. Does it matter?"}</p>
        </Said>
      </div>
    </>
  );
}
