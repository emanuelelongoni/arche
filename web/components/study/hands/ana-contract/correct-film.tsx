"use client";

import { useMemo, useRef, useState } from "react";
import { Choose, Grip, Scrub } from "../kit";
import { clamp, dec } from "../numbers";
import { END, LAWS, N, correct, drawn, filling, gap, time, wait, type Film } from "./films";
import "./contract.css";

const FIRST = [[1, 2.5, 0.5, 3, 2], [1, 3, 0, 2, 1], [0, 0, 1.5, 0.5, 2]];
const VIEW: [number, number][] = [[-2, 4], [-1, 8], [0, 5]];
const [L, S, B, H] = [50, 860, 340, 310];
const fact = (k: number): number => (k ? k * fact(k - 1) : 1);

/** The reader's own wrong film is corrected again and again. Where does it go? */
export default function CorrectFilm() {
  const [which, setWhich] = useState(0);
  const [knots, setKnots] = useState(FIRST[0]);
  const [k, setK] = useState(1);
  const svg = useRef<SVGSVGElement>(null);
  const law = LAWS[which];
  const [lo, hi] = VIEW[which];
  const c = wait(knots);
  const films = useMemo(() => {
    const all: Film[] = [drawn(knots)];
    for (let i = 0; i < 9; i++) all.push(correct(law, all[i]));
    return all;
  }, [knots, law]);
  const goal = useMemo(() => Array.from({ length: N + 1 }, (_, i) => (law.real ?? filling(c))(time(i))), [law, c]);
  const X = (t: number) => L + (t / END) * S;
  const Y = (x: number) => B - ((x - lo) / (hi - lo)) * H;
  /** Only what lies in the drawing. */
  const line = (x: Film) => {
    let [d, pen] = ["", "M"];
    x.forEach((v, i) => {
      if (v < lo || v > hi) return void (pen = "M");
      d += `${pen}${X(time(i)).toFixed(1)} ${Y(v).toFixed(1)}`;
      pen = "L";
    });
    return d;
  };
  const top = Math.min(hi, 4);
  const lift = (i: number, v: number) => setKnots(knots.map((o, j) => (j === i ? clamp(Math.round(v * 4) / 4, Math.max(lo, -1), top) : o)));
  const [before, now] = [gap(films[0], goal), gap(films[k], goal)];
  const few = (v: number) => dec(v, v < 0.1 ? 4 : 2);
  return (
    <>
      <p>
        Draw a wrong film: pull the five points. Then correct it <Scrub value={k} min={0} max={9} px={22} label="Number of corrections" on={setK} /> {k === 1 ? "time" : "times"}.
      </p>
      <Choose names={LAWS.map((l) => l.name)} at={which} on={(i) => (setWhich(i), setKnots(FIRST[i]))} label="The law" />
      <svg ref={svg} viewBox="0 0 960 380" className="art" role="group" aria-label={`Your film, and the film after ${k} corrections`}>
        <path className="axis" d={`M${L} ${Y(0)}H${L + S}M${L} ${B}V${B - H}`} />
        <path className="film-wrong" d={line(films[0])} />
        {films.slice(1, k).map((f, i) => (
          <path key={i} className="film-between" d={line(f)} />
        ))}
        <path className="goal" d={line(goal)} />
        {k > 0 && <path className="hop hop-a film-now" d={line(films[k])} />}
        {knots.map((v, i) => (
          <Grip key={i} svg={svg} x={X((i / 4) * END)} y={Y(v)} now={v} min={Math.max(lo, -1)} max={top} kind="b" label={`Your film, point ${i + 1}`} move={(_, y) => lift(i, lo + ((B - y) / H) * (hi - lo))} nudge={(d) => lift(i, v + d / 4)} />
        ))}
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
        {law.real ? (
          <>
            <p className="big">
              {k === 0 ? `Your film misses the true one by ${few(before)}.` : `After ${k === 1 ? "one correction" : `${k} corrections`} it misses the true film by ${few(now)}.`}
            </p>
            <p>
              Here <i>L</i> = 1, and the time goes from 0 to 2. So after {k === 1 ? "one correction" : `${k} corrections`} the distance is certainly at most <span className="fr"><sup>2<sup>{k}</sup></sup>⁄<sub>{k}!</sub></span> times what it was, and this is {few((2 ** k / fact(k)) * before)}. {k === 1 ? "One correction alone need not help." : k > 2 ? "However you draw, the corrections lead to the one true film." : ""}
            </p>
          </>
        ) : (
          <>
            <p className="big">{c === Infinity ? "The bucket stays empty for ever." : c === 0 ? "The corrections lead to the bucket that fills at once." : c === END ? "The bucket waits until the end." : `The corrections lead to the bucket that waits until ${dec(c, 1)}.`}</p>
            <p>
              {c === Infinity
                ? "Your film is true, and every correction leaves it alone. Now lift a point."
                : `They lead to a true film, but which one depends on your drawing: on how long it stays at 0 at the beginning. ${c === 0 ? "Pull the first points down to 0." : "Lift the first point, and it is another one."}`}
            </p>
          </>
        )}
      </div>
    </>
  );
}
