"use client";

import { useState } from "react";
import { Choose, kept } from "../kit";
import { answer, awake, four, hoursOf, opening, type Watch } from "./watch-table";
import "../alg-shared/small.css";

const WHO = ["Ada", "Ben", "Cleo", "Dan"];
const night = kept({ w: ["011110", "100011", "110001", "001100"].map((r) => [...r].map((c) => c === "1")) as Watch });

function Table({ w, lit, press, name }: { w: Watch; lit: (x: number, y: number) => boolean; press: (x: number, y: number) => void; name: (x: number, y: number) => string }) {
  return (
    <div style={{ overflowX: "auto" }}>
      <table className="cellgrid">
        <thead>
          <tr>
            <th />
            {hoursOf(w).map((y) => (
              <th key={y}>{y + 1}</th>
            ))}
          </tr>
        </thead>
        <tbody>
          {w.map((row, x) => (
            <tr key={x}>
              <th scope="row">{WHO[x]}</th>
              {row.map((on, y) => (
                <td key={y}>
                  <button type="button" style={{ minWidth: 40 }} data-soft={lit(x, y) || undefined} aria-label={name(x, y)} onClick={() => press(x, y)}>
                    {on ? "●" : "○"}
                  </button>
                </td>
              ))}
            </tr>
          ))}
        </tbody>
      </table>
    </div>
  );
}

/** The reader makes a night, and sees what the four sentences with "every" and "some" say about it. */
function Night() {
  const { w } = night.use();
  const [k, pick] = useState(0);
  const f = four(w);
  const all = [
    { sign: "∀y ∃x W(x, y)", yes: f.night === undefined, say: f.night === undefined ? "In each column there is a full circle." : `In hour ${f.night + 1} everybody sleeps. One such column is enough.`, lit: (x: number, y: number) => (f.night === undefined ? x === awake(w, y)[0] : y === f.night) },
    { sign: "∃x ∀y W(x, y)", yes: f.always !== undefined, say: f.always === undefined ? "Each row has an empty circle." : `The row of ${WHO[f.always]} is full.`, lit: (x: number, y: number) => (f.always === undefined ? y === w[x].indexOf(false) : x === f.always) },
    { sign: "∀x ∃y W(x, y)", yes: f.sleeper === undefined, say: f.sleeper === undefined ? "In each row there is a full circle." : `${WHO[f.sleeper]} sleeps all the time.`, lit: (x: number, y: number) => (f.sleeper === undefined ? y === w[x].indexOf(true) : x === f.sleeper) },
    { sign: "∃y ∀x W(x, y)", yes: f.full !== undefined, say: f.full === undefined ? "Each column has an empty circle." : `In hour ${f.full + 1} all four are awake.`, lit: (x: number, y: number) => (f.full === undefined ? x === w.findIndex((r) => !r[y]) : y === f.full) },
  ];
  const swap = all[0].yes && !all[1].yes;
  return (
    <>
      <p>Make a night of your own. Press a circle, and somebody wakes up or falls asleep. Then choose a sentence.</p>
      <Choose names={all.map((s) => s.sign)} at={k} on={pick} label="The sentence" />
      <div className="duo duo--even">
        <Table w={w} lit={all[k].lit} name={(x, y) => `${WHO[x]}, hour ${y + 1}: ${w[x][y] ? "awake" : "asleep"}`} press={(x, y) => night.set({ w: w.map((r, i) => (i === x ? r.map((o, j) => (j === y ? !o : o)) : r)) })} />
        <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as React.CSSProperties}>
          <p className="big">{all[k].yes ? "It is true." : "It is false."}</p>
          <p>{all[k].say}</p>
          <p>
            Of the four, {all.filter((s) => s.yes).length === 0 ? "none is true" : all.filter((s) => s.yes).length === 4 ? "all are true" : `${["one is", "two are", "three are"][all.filter((s) => s.yes).length - 1]} true`} for this night.{" "}
            {swap ? "Each hour has somebody, and nobody has every hour." : all[1].yes ? "And the first is true because the second is." : ""}
          </p>
        </div>
      </div>
    </>
  );
}

/** Two players read a sentence from left to right. The reader takes a seat, and the other player never makes a mistake. */
function Game() {
  const { w } = night.use();
  const [person, setPerson] = useState(0); // 1: the believer names a person first
  const [seat, setSeat] = useState(0); // 0: the reader doubts
  const [said, say] = useState<number | null>(null);
  const [round, setRound] = useState(0);
  const first = !!person;
  const mine = first === (seat === 1); // the reader moves first
  const size = (p: boolean) => (p ? w.length : w[0].length);
  const open = opening(w, first) ?? round % size(first);
  const one = mine ? said : open;
  const two = mine ? (said === null ? null : answer(w, first, said)) : said;
  const [x, y] = first ? [one, two] : [two, one];
  const over = x !== null && y !== null;
  const believer = over && w[x][y];
  const safe = first ? opening(w, true) !== undefined : opening(w, false) === undefined; // the believer can make sure to win
  const again = () => (say(null), setRound(round + 1));
  const turn = mine ? first : !first; // the reader names a person
  return (
    <>
      <p>Your night again, and now it is played. Which sentence, and which seat do you take?</p>
      <div className="hands__acts">
        <Choose names={["∀y ∃x W(x, y)", "∃x ∀y W(x, y)"]} at={person} on={(i) => (setPerson(i), say(null))} label="The sentence" />
        <Choose names={["I doubt it", "I believe it"]} at={seat} on={(i) => (setSeat(i), say(null))} label="Your seat" />
      </div>
      <div className="duo duo--even">
        <Table w={w} lit={(i, j) => (over ? i === x && j === y : i === x || j === y)} name={(i, j) => (turn ? `Name ${WHO[i]}` : `Name hour ${j + 1}`) + `, at ${WHO[i]}, hour ${j + 1}`} press={(i, j) => say(turn ? i : j)} />
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p>{mine ? `You move first, and I hear it. Press in the ${turn ? "row of a person" : "column of an hour"}.` : `I move first, and name ${first ? WHO[open] : `hour ${open + 1}`}. Now press in the ${turn ? "row of a person" : "column of an hour"}.`}</p>
          <p className="big">{over ? (believer === (seat === 1) ? "You have won." : "I have won.") : "Your move."}</p>
          <p>{over ? `${mine ? `I answer with ${first ? `hour ${y + 1}` : WHO[x]}. ` : ""}${WHO[x]} ${believer ? "is awake" : "sleeps"} in hour ${y + 1}.` : ""}</p>
          {over && <p>{safe === (seat === 1) ? "In this seat you can always win, whatever I do." : "In this seat you cannot make sure to win, for I can always spoil it."}</p>}
          {over && (
            <p>
              <button type="button" className="btn" onClick={again}>
                Again
              </button>
            </p>
          )}
        </div>
      </div>
    </>
  );
}

export default function WatchTool({ show = "table" }: { show?: "table" | "game" }) {
  return show === "game" ? <Game /> : <Night />;
}
