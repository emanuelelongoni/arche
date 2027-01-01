"use client";

import { kept } from "../kit";
import { TABLES, without } from "./lines";
import "../nt-division/division.css";
import "./infinity.css";

const own = kept({ at: 4 });
const spell = (t: string) => t.split("").join(" ");

/** The thirteen tables of thirteen people. The reader sends the people of one table home and sees the evenings that are left. */
export default function Thirteen() {
  const { at } = own.use();
  const gone = TABLES[at];
  const left = without(gone);
  return (
    <>
      <p>Thirteen people, thirteen tables, and the hosts are not marked. Touch a table, and its four people go home.</p>
      <div className="duo">
        <div className="geo-tables" role="group" aria-label="The thirteen tables">
          {TABLES.map((t, i) => (
            <button key={t} type="button" aria-pressed={i === at} aria-label={`The table ${spell(t)}`} onClick={() => own.set({ at: i })}>
              {[...t].map((p) => (
                <span key={p} data-gone={gone.includes(p) || undefined}>
                  {p}
                </span>
              ))}
            </button>
          ))}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "18em" } as React.CSSProperties}>
          <p className="big">{[...gone].slice(0, 3).join(", ")} and {gone[3]} go home.</p>
          <div className="geo-evenings">
            {left.map((e) => (
              <div key={e.host}>
                <span>without {e.host}</span>
                {e.tables.map((t) => (
                  <b key={t}>{t}</b>
                ))}
              </div>
            ))}
          </div>
          <p>
            Each row is an evening: three tables with all nine who are left. {gone === "JKLM" ? "These four were the hosts of the story, and the timetable is the old one." : `Now ${gone[0]} was the host of the first row, and nobody can tell from the tables that it was not always so.`}
          </p>
        </div>
      </div>
    </>
  );
}
