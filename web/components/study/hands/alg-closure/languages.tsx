"use client";

import { useState } from "react";
import { listed } from "../alg-shared/press";
import { common, speak, type Fits } from "./fits";
import "../alg-shared/small.css";

const WHO = ["Ada", "Ben", "Cem", "Dora", "Eva"];
const WHAT = ["English", "French", "German", "Italian", "Spanish"];
const FITS: Fits = ["11100", "11010", "10100", "01011", "11101"].map((r) => [...r].map((c) => c === "1"));

/** Who speaks what: the reader chooses a group and may change the table. The question goes there, back, and there again. */
export default function Languages() {
  const [fits, put] = useState(FITS);
  const [group, setGroup] = useState([2, 4]);
  const first = common(fits, group);
  const back = speak(fits, first);
  const third = common(fits, back);
  const new_ = back.filter((x) => !group.includes(x));
  const names = (o: number[], of: string[]) => listed(o.map((i) => of[i]));
  return (
    <>
      <p>Press names to choose a group. Press a place in the table if somebody shall learn a language, or forget it.</p>
      <div className="duo">
        <div style={{ overflowX: "auto" }}>
          <table className="cellgrid">
            <thead>
              <tr>
                <th />
                {WHAT.map((l, y) => (
                  <th key={l} style={first.includes(y) ? { fontWeight: 600, color: "var(--canopy-deep)" } : undefined}>
                    <abbr title={l} style={{ textDecoration: "none" }}>
                      {l.slice(0, 2)}
                    </abbr>
                  </th>
                ))}
              </tr>
            </thead>
            <tbody>
              {fits.map((row, x) => (
                <tr key={x}>
                  <th scope="row">
                    <button type="button" aria-pressed={group.includes(x)} data-lit={group.includes(x) || undefined} data-other={new_.includes(x) || undefined} onClick={() => setGroup(group.includes(x) ? group.filter((g) => g !== x) : [...group, x].sort())}>
                      {WHO[x]}
                    </button>
                  </th>
                  {row.map((f, y) => (
                    <td key={y}>
                      <button type="button" aria-pressed={f} aria-label={`${WHO[x]} speaks ${WHAT[y]}`} data-soft={(f && back.includes(x) && first.includes(y)) || undefined} onClick={() => put(fits.map((r, i) => (i === x ? r.map((o, j) => (j === y ? !o : o)) : r)))}>
                        {f ? "●" : ""}
                      </button>
                    </td>
                  ))}
                </tr>
              ))}
            </tbody>
          </table>
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
          <p>
            <span className="lab">Which languages do they all speak?</span>
            <br />
            {!group.length ? "Nobody has been chosen, so nobody objects: all five." : first.length ? `${names(first, WHAT)}.` : "None."}
          </p>
          <p>
            <span className="lab">Who speaks all of these?</span>
            <br />
            {first.length ? (back.length ? `${names(back, WHO)}.` : "Nobody.") : "Everybody, for nothing is asked."}
            {group.length > 0 && new_.length > 0 && ` So ${names(new_, WHO)} can join.`}
            {group.length > 0 && !new_.length && " Nobody else can join."}
          </p>
          <p>
            <span className="lab">And which languages do all of these speak?</span>
            <br />
            {third.length ? `${names(third, WHAT)}.` : "None."}
          </p>
          <p className="big">{third.join() === first.join() ? "The third answer is the first." : ""}</p>
        </div>
      </div>
    </>
  );
}
