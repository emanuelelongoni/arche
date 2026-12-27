"use client";

import { useState } from "react";
import { listed } from "../alg-shared/press";
import { Choose, Scrub } from "../kit";
import { EQS, line, truth } from "./clocks";
import "../alg-shared/small.css";

/** One sentence, and a clock with as many hours as the reader likes: the last line decides, and it is another one in each world. */
export default function OwnClock() {
  const [q, setQ] = useState(9);
  const [e, setE] = useState(3);
  const [every, setEvery] = useState(0);
  const l = line(e, q);
  const ok = l.map((v) => v.l === v.r);
  const ones = ok.filter(Boolean).length;
  const yes = truth(e, q, !!every);
  const where = Array.from({ length: 12 }, (_, i) => i + 1).filter((k) => truth(e, k, !!every));
  return (
    <>
      <p>
        A clock with <Scrub value={q} min={1} max={12} label="Hours" on={setQ} /> {q === 1 ? "hour" : "hours"}. Which sentence is put to it?
      </p>
      <div className="hands__acts">
        <Choose names={["there is a y with", "for every y"]} at={every} on={setEvery} label="The quantifier" />
        <Choose names={EQS.map((x) => x.name)} at={e} on={setE} label="The equation" />
      </div>
      <div style={{ overflowX: "auto" }}>
        <table className="cellgrid" style={{ margin: "14px 0", borderSpacing: "2px 4px" }}>
          <tbody>
            <tr>
              <th scope="row">y</th>
              {l.map((_, y) => (
                <td key={y} style={{ minWidth: "clamp(21px, 4vw, 36px)" }}>{y}</td>
              ))}
            </tr>
            <tr>
              <th scope="row">left</th>
              {l.map((v, y) => (
                <td key={y}>{v.l}</td>
              ))}
            </tr>
            <tr>
              <th scope="row">right</th>
              {l.map((v, y) => (
                <td key={y}>{v.r}</td>
              ))}
            </tr>
            <tr>
              <th scope="row">true?</th>
              {ok.map((o, y) => (
                <td key={y}>
                  <span className="cell" style={{ minWidth: 0, minHeight: 32, padding: 0 }} data-lit={o || undefined}>
                    {o ? 1 : 0}
                  </span>
                </td>
              ))}
            </tr>
          </tbody>
        </table>
      </div>
      <div aria-live="polite" style={{ minHeight: "8.5em" }}>
        <p className="big">{yes ? "This clock says yes." : "This clock says no."}</p>
        <p>
          {every
            ? yes
              ? "There is no 0 in the last line."
              : `One 0 in the last line is enough, for example at y = ${ok.indexOf(false)}.`
            : yes
              ? `There ${ones === 1 ? "is one 1" : `are ${ones} ones`} in the last line. One would be enough.`
              : "There is no 1 in the last line."}
        </p>
        <p>{where.length === 12 ? "All clocks with up to 12 hours say yes." : `Of the clocks with 1 to 12 hours, ${where.length === 1 ? `only the one with ${where[0]} says` : `those with ${listed(where)} say`} yes.`}</p>
      </div>
    </>
  );
}
