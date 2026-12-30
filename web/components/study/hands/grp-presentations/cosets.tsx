"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { count, gap, type Step } from "./groups";
import "./presentations.css";

const ORDERS = [3, 4, 5, 6];
const MOST = 36;
const rules = (n: number) => ["aa", "bbb", "ab".repeat(n)];

/** The reader invents rows in the gaps of a table of cosets, and the rules fill in the rest. */
export default function Cosets() {
  const [which, setWhich] = useState(0);
  const [steps, setSteps] = useState<Step[]>([]);
  const n = ORDERS[which];
  const { table, rows, merged } = count(rules(n), ["ab"], steps);
  const before = steps.length ? count(rules(n), ["ab"], steps.slice(0, -1)) : null;
  const fell = before ? merged.length - before.merged.length : 0;
  const open = gap(table, "ab");
  const full = rows >= MOST;
  const list = [...table].sort((x, y) => x[0] - y[0]);
  const filled = list.reduce((s, [, r]) => s + ["a", "b"].filter((c) => r[c] !== undefined).length, 0);
  const was = before ? [...before.table.values()].reduce((s, r) => s + ["a", "b"].filter((c) => r[c] !== undefined).length, 0) : 0;
  const parts = Array.from({ length: Math.ceil(list.length / 12) }, (_, i) => list.slice(12 * i, 12 * i + 12));
  const invent = (s: Step) => !full && setSteps([...steps, s]);
  return (
    <>
      <p>
        The rules are <i>a</i>² = <i>b</i>³ = (<i>ab</i>)
        <sup>{n}</sup> = <i>e</i>, and the row 1 is the subgroup of the powers of <i>ab</i>. Press a gap to invent a new row there. Everything that follows from the rules is filled in at once.
      </p>
      <Choose
        names={ORDERS.map((k) => (
          <span key={k}>
            (<i>ab</i>)<sup>{k}</sup> = <i>e</i>
          </span>
        ))}
        at={which}
        on={(i) => {
          setWhich(i);
          setSteps([]);
        }}
        label="The third rule"
      />
      <div className="rowsets">
        {parts.map((part, i) => (
          <table key={i} className="rows">
            <thead>
              <tr>
                <th scope="col">row</th>
                <th scope="col"><i>a</i></th>
                <th scope="col"><i>b</i></th>
              </tr>
            </thead>
            <tbody>
              {part.map(([row, at]) => (
                <tr key={row}>
                  <th scope="row">{row}</th>
                  {["a", "b"].map((c) => (
                    <td key={c} className={before && before.table.get(row)?.[c] !== at[c] ? "new" : ""}>
                      {at[c] ?? (
                        <button type="button" disabled={full} aria-label={`Invent a row for ${row} times ${c}`} onClick={() => invent({ row, letter: c })}>
                          ?
                        </button>
                      )}
                    </td>
                  ))}
                </tr>
              ))}
            </tbody>
          </table>
        ))}
      </div>
      <div className="choose">
        <button type="button" disabled={!open || full} onClick={() => open && invent(open)}>
          Fill the first gap
        </button>
        <button type="button" disabled={!steps.length} onClick={() => setSteps([])}>
          Begin again
        </button>
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
        {!open ? (
          <>
            <p className="big">The table is closed. There are {table.size} rows.</p>
            <p>
              So the powers of <i>ab</i> have {table.size} cosets. There are at most {n} of these powers, so the group has at most {table.size} · {n} = {table.size * n} elements.
              {rows > table.size && ` You invented ${rows - 1} rows besides the first, and ${rows - table.size} of them turned out to be old ones.`}
            </p>
          </>
        ) : full ? (
          <p>
            {rows} rows have been invented, and there are still gaps. {n === 6 ? "Whether the table will ever close it does not say." : "With other choices it closes earlier."}
          </p>
        ) : before ? (
          <p>
            The new row is the row {rows}. {fell ? `The rules show that ${fell === 1 ? "one row is" : `${fell} rows are`} the same as an older one, so the table has become shorter: ${merged.slice(-fell).map(([x, y]) => `row ${x} is row ${y}`).join(", ")}.` : filled - was > 1 ? `Besides your entry ${filled - was - 1 === 1 ? "one more follows" : `${filled - was - 1} more follow`} from the rules.` : "Nothing else follows yet."}
          </p>
        ) : (
          <p>
            At the beginning there is one row, and nothing is known about it but that <i>ab</i> leads back to it.
          </p>
        )}
      </div>
    </>
  );
}
