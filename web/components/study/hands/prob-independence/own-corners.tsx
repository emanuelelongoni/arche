"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { gcd } from "../numbers";
import { Fr, Say } from "../prob-shared/parts";
import { can, move, RULES, START, total } from "./corners";
import "../prob-chance/chance.css";
import "./independence.css";

const Part = ({ n, d }: { n: number; d: number }) => (n === 0 ? <>0</> : <Fr n={n / gcd(n, d)} d={d / gcd(n, d)} />);

/** Grains for the weights of X and Y. A move takes one from each of two opposite corners and lays them on the two others, so no row and no column notices it. */
export default function OwnCorners() {
  const [t, lay] = useState(START);
  const [from, pick] = useState<[number, number] | null>(null);
  const [at, choose] = useState(1);
  const [met, note] = useState([START]);
  const g = RULES[at].g;
  const [before, now] = [total(START, g), total(t, g)];
  const all = met.map((m) => total(m, g));
  const [low, high] = [Math.min(...all), Math.max(...all)];
  const press = (x: number, y: number) => {
    if (!from) return pick([x, y]);
    if (can(t, from, [x, y])) {
      const next = move(t, from, [x, y]);
      lay(next);
      note([...met, next]);
    }
    pick(null);
  };
  return (
    <>
      <p>Press a cell with grains, and then another one in a different row and column. One grain moves from each of them to the two other corners.</p>
      <Choose names={RULES.map((r) => r.name)} at={at} on={choose} label="What is averaged" />
      <div className="duo">
        <div>
          <div className="pi-grid">
            <span>Y</span>
            {[1, 2, 3].map((x) => <span key={x}>{x}</span>)}
            <span aria-hidden="true">Σ</span>
            {[2, 1, 0].map((y) => [
              <span key={`r${y}`}>{y + 1}</span>,
              ...[0, 1, 2].map((x) => {
                const on = from?.[0] === x && from[1] === y;
                return (
                  <button key={`${x}${y}`} type="button" aria-pressed={on} aria-label={`X = ${x + 1}, Y = ${y + 1}: ${t[y][x]} ${t[y][x] === 1 ? "grain" : "grains"}`} disabled={from ? !on && !can(t, from, [x, y]) : t[y][x] === 0} onClick={() => press(x, y)}>
                    {Array.from({ length: t[y][x] }, (_, i) => <i key={i} />)}
                  </button>
                );
              }),
              <span key={`s${y}`}>{t[y].reduce((a, b) => a + b, 0)}</span>,
            ])}
            <span>Σ</span>
            {[0, 1, 2].map((x) => <span key={x}>{t.reduce((a, r) => a + r[x], 0)}</span>)}
            <span>X</span>
          </div>
          <div className="hands__acts">
            <button type="button" className="btn" onClick={() => { lay(START); note([START]); pick(null); }}>Begin again</button>
          </div>
        </div>
        <Say tall={12.5} narrow={19}>
          <p className="big">
            The average of {RULES[at].name} is <Part n={now} d={18} />.
          </p>
          <p>
            It began with <Part n={before} d={18} />. {at === 0 ? "No move can change it." : now === before ? "It is the same now." : "It has noticed the moves."}
          </p>
          {low < high && (
            <p>
              Your smallest so far is <Part n={low} d={18} />, and your largest <Part n={high} d={18} />.
            </p>
          )}
          <p>All six sums at the border stay at 6, so the law of X and the law of Y are always the same.</p>
        </Say>
      </div>
    </>
  );
}
