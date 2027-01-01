"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import "../alg-shared/small.css";

const SHOWN = 12;
const ASKS = ["a 1 somewhere?", "a 1 among the first five?", "infinitely many ones?"];

/** The reader writes on the endless tape, and builds the machine: how many places may it read before it answers? */
export default function ReadingMachine() {
  const [s, write] = useState<number[]>(Array.from({ length: SHOWN }, (_, i) => (i === 8 ? 1 : 0)));
  const [rest, setRest] = useState(0);
  const [n, setN] = useState(6);
  const [k, ask] = useState(0);
  const seen = s.slice(0, n);
  const says = k === 0 ? seen.includes(1) : k === 1 ? seen.slice(0, 5).includes(1) : seen.at(-1) === 1;
  const is = k === 0 ? s.includes(1) || !!rest : k === 1 ? s.slice(0, 5).includes(1) : !!rest;
  const safe = k === 1 && n >= 5;
  return (
    <>
      <p>
        The machine reads <Scrub value={n} min={0} max={SHOWN} label="Members that the machine reads" on={setN} /> {n === 1 ? "member" : "members"} of the sequence and answers. What is it asked?
      </p>
      <Choose names={ASKS} at={k} on={ask} label="The question" />
      <div className="keyrow" role="group" aria-label="The tape" style={{ marginTop: 18, alignItems: "center" }}>
        {s.map((v, i) => (
          <button key={i} type="button" aria-label={`Member ${i + 1} is ${v}`} style={{ borderBottom: `4px solid ${i < n ? "var(--canopy)" : "transparent"}`, opacity: i < n ? 1 : 0.62 }} onClick={() => write(s.map((o, j) => (i === j ? 1 - o : o)))}>
            {v}
          </button>
        ))}
      </div>
      <Choose names={["then noughts for ever", "then ones for ever"]} at={rest} on={setRest} label="The rest of the tape" />
      <div aria-live="polite" style={{ minHeight: "10em", marginTop: 14 }}>
        <p className="big">
          It says {says ? "yes" : "no"}, and it is {says === is ? "right" : "wrong"}.
        </p>
        <p>
          {k === 0
            ? says
              ? "It has read a 1, and nothing that comes later can change this."
              : "It has read no 1, and has to say something."
            : k === 1
              ? n >= 5
                ? "It has read all that the question is about."
                : says
                  ? "It has read a 1 already."
                  : `It has not seen ${n === 4 ? "the fifth member" : `the members ${n + 1} to 5`}.`
              : "It has read a beginning, and the question is about the end. It repeats the last member that it has read, and any other way would be no better."}
        </p>
        <p>{safe ? "Write what you like, and this machine is right. It could even stop after five members." : says === is ? "Can you write a sequence for which it is wrong? Change only what it has not read." : k === 1 ? "Let it read further." : "You may let it read further. But then you write further on, and win again."}</p>
      </div>
    </>
  );
}
