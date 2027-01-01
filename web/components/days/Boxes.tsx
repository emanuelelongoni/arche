"use client";

import { Oswald } from "next/font/google";
import { useEffect, useState, type KeyboardEvent } from "react";
import { loops, seeded, shuffled } from "../../lib/days/boxes";
import { Stage, type PostProps } from "./Stage";

const display = Oswald({ weight: "500", subsets: ["latin"], variable: "--day-display", preload: false });
const N = 100;
const HALF = N / 2;
const point = (i: number) => `${(i % 10) * 10 + 5} ${Math.floor(i / 10) * 10 + 5}`;

export default function Boxes({ post }: PostProps) {
  // The first arrangement is the same for the server and the browser.
  const [inside, setInside] = useState(() => shuffled(N, seeded(4)));
  const [who, setWho] = useState<number | null>(null);
  const [steps, setSteps] = useState(0);
  const [sent, setSent] = useState(false);
  // Whether the arrangement on the wall has been counted as a game. It stays so when somebody looks at a single way.
  const [counted, setCounted] = useState(false);
  const [games, setGames] = useState({ played: 0, won: 0 });
  const [here, setHere] = useState(0);
  const all = loops(inside);
  const loop = who === null ? [] : all.find((l) => l.includes(who))!;
  const way = who === null ? [] : [...loop.slice(loop.indexOf(who)), ...loop.slice(0, loop.indexOf(who))];
  const open = way.slice(0, steps);
  const found = who !== null && steps === way.length;
  // One box after another, up to the fiftieth.
  useEffect(() => {
    if (who === null || steps >= Math.min(way.length, HALF)) return;
    const wait = setTimeout(() => setSteps(steps + 1), 110);
    return () => clearTimeout(wait);
  }, [who, steps, way.length]);
  const again = () => {
    setInside(shuffled(N));
    setWho(null);
    setSteps(0);
    setSent(false);
    setCounted(false);
  };
  const send = (n: number) => {
    let won = 0;
    let last = inside;
    // The arrangement on the wall counts once. After it, new ones.
    for (let i = 0; i < n; i++) {
      if (i || counted) last = shuffled(N);
      if (loops(last)[0].length <= HALF) won++;
    }
    setInside(last);
    setGames({ played: games.played + n, won: games.won + won });
    setWho(null);
    setSteps(0);
    setSent(true);
    setCounted(true);
  };
  const choose = (i: number) => {
    setSent(false);
    setWho(i);
    setSteps(1);
  };
  const move = (e: KeyboardEvent<HTMLDivElement>) => {
    const by = { ArrowLeft: -1, ArrowRight: 1, ArrowUp: -10, ArrowDown: 10 }[e.key];
    if (!by || here + by < 0 || here + by >= N) return;
    e.preventDefault();
    setHere(here + by);
    e.currentTarget.querySelectorAll("button")[here + by].focus();
  };
  const longest = all[0].length;
  const drawn = sent ? all : who === null ? [] : [open];
  const told = sent
    ? longest <= HALF
      ? `The longest loop has ${longest} boxes. All hundred have found their number.`
      : `The longest loop has ${longest} boxes. These ${longest} people don’t find their number, and all have lost.`
    : who === null
      ? ""
      : found
        ? `Number ${who + 1} has found itself, after ${steps} ${steps === 1 ? "box" : "boxes"}.`
        : steps >= HALF
          ? `Fifty boxes are open, and number ${who + 1} has not turned up.`
          : `Number ${who + 1} opens box ${open.at(-1)! + 1} and finds ${inside[open.at(-1)!] + 1}.`;
  return (
    <Stage
      post={post}
      className={display.variable}
      art={
        <div className="lockers">
          <div className="lockers__doors" role="group" aria-label="A hundred boxes with the numbers 1 to 100. Press one, and the person with this number goes in." onKeyDown={move}>
            {inside.map((number, i) => {
              const at = all.findIndex((l) => l.includes(i));
              const isOpen = sent || open.includes(i);
              return (
                <button
                  key={i}
                  type="button"
                  tabIndex={i === here ? 0 : -1}
                  className={[isOpen && "is-open", sent && at === 0 && longest > HALF && "is-lost", who === i && "is-who"].filter(Boolean).join(" ") || undefined}
                  aria-label={`Box ${i + 1}${isOpen ? `, in it ${number + 1}` : ""}`}
                  onClick={() => (setHere(i), choose(i))}
                >
                  <i>{i + 1}</i>
                  {isOpen && <b>{number + 1}</b>}
                </button>
              );
            })}
          </div>
          <svg viewBox="0 0 100 100" aria-hidden="true">
            {drawn.map((l, k) => (
              <path key={k} className={sent && !(k === 0 && longest > HALF) ? "is-short" : ""} d={`M${l.map(point).join("L")}${sent || found ? "Z" : ""}`} />
            ))}
          </svg>
        </div>
      }
    >
      <p className="stage__told" role="status">
        {told}
        {games.played > 0 && ` Games so far: ${games.played.toLocaleString("en-GB")}. Won: ${games.won.toLocaleString("en-GB")}.`}
      </p>
      <div className="stage__acts">
        <button type="button" className="is-main" onClick={() => send(1)}>
          {counted ? "Another game" : "Send in all hundred"}
        </button>
        <button type="button" onClick={() => send(1000)}>
          A thousand games
        </button>
        {(who !== null || sent) && (
          <button type="button" onClick={again}>
            Close the boxes
          </button>
        )}
      </div>
    </Stage>
  );
}
