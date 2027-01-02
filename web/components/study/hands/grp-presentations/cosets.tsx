"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { count, gap, type Step } from "./groups";
import "./presentations.css";

const ORDERS = [3, 4, 5, 6];
const MOST = 36;
const rules = (n: number) => ["aa", "bbb", "ab".repeat(n)];

/** The rows as points on a circle. A line is a, an arrow is b. Rows that a letter leaves where they are carry a small ring. */
function Net({ list }: { list: [number, Record<string, number>][] }) {
  const at = new Map(list.map(([row], i): [number, [number, number]] => [row, [Math.sin((2 * Math.PI * i) / list.length), -Math.cos((2 * Math.PI * i) / list.length)]]));
  const P = ([x, y]: [number, number], r = 104) => [320 + 1.5 * r * x, 132 + r * y];
  return (
    <svg viewBox="0 0 640 268" className="art rules" role="img" aria-label={`The table as a net with ${list.length} points`}>
      {list.map(([row, to]) => {
        const p = at.get(row)!;
        const [x, y] = P(p);
        const [u, v] = P(p, 116);
        const a = to.a !== undefined && P(at.get(to.a)!);
        const b = to.b !== undefined && P(at.get(to.b)!);
        const d = b ? Math.hypot(b[0] - x, b[1] - y) : 0;
        // Each arrow bends towards the middle, so that it does not run behind the points between.
        const pull = d ? Math.min(0.75, 28 / Math.max(1, Math.hypot(320 - (x + (b ? b[0] : x)) / 2, 132 - (y + (b ? b[1] : y)) / 2))) : 0;
        const [ux, uy] = b && d ? [(b[0] - x) / d, (b[1] - y) / d] : [0, 0];
        // An arrow through the middle bends to the side, so that it does not lie on the line for a.
        const through = b && Math.hypot(320 - (x + b[0]) / 2, 132 - (y + b[1]) / 2) < 1;
        const bow = !b || !d ? [0, 0] : through ? [320 - 28 * uy, 132 + 28 * ux] : [((x + b[0]) / 2) * (1 - pull) + 320 * pull, ((y + b[1]) / 2) * (1 - pull) + 132 * pull];
        // The head stands in the middle of the arrow, where no other arrow begins or ends.
        const [mx, my] = b && d ? [(x + 2 * bow[0] + b[0]) / 4 + 5 * ux, (y + 2 * bow[1] + b[1]) / 4 + 5 * uy] : [0, 0];
        return (
          <g key={row}>
            {a && to.a > row && <path className="way" d={`M${x} ${y}L${a[0]} ${a[1]}`} />}
            {to.a === row && <circle className="way" cx={u} cy={v} r="12" />}
            {b && d > 0 && <path className="way way--b" d={`M${x} ${y}Q${bow[0]} ${bow[1]} ${b[0]} ${b[1]}M${mx - 10 * ux - 5 * uy} ${my - 10 * uy + 5 * ux}L${mx} ${my}L${mx - 10 * ux + 5 * uy} ${my - 10 * uy - 5 * ux}`} />}
            {to.b === row && <circle className="way way--b" cx={u} cy={v} r="16" />}
          </g>
        );
      })}
      {list.map(([row]) => {
        const [x, y] = P(at.get(row)!);
        return (
          <g key={row}>
            <circle className="dot dot--open" cx={x} cy={y} r="12" />
            <text x={x} y={y + 5} textAnchor="middle" style={{ fontSize: 14 }}>{row}</text>
          </g>
        );
      })}
    </svg>
  );
}

/** The reader invents rows in the gaps of a table of cosets, and the rules fill in the rest. */
export default function Cosets() {
  const [which, setWhich] = useState(2);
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
        <sup>{n}</sup> = <i>e</i>, and the row 1 is the subgroup of the powers of <i>ab</i>. Press a gap to invent a new row there. Then each rule is followed from both of its ends in every row. A single missing step is filled in, and rows that must be the same are united.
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
      <div className="choose">
        <button type="button" disabled={!open || full} onClick={() => open && invent(open)}>
          Fill the first gap
        </button>
        <button type="button" disabled={!steps.length} onClick={() => setSteps([])}>
          Begin again
        </button>
      </div>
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
      {list.length <= 14 && (
        <>
      <Net list={list} />
      <p>
        The same as a net: a straight green line joins two rows that <i>a</i> exchanges, and a curved arrow shows <i>b</i>. A ring means that the letter leaves the row where it is.
      </p>
        </>
      )}
      {list.length > 14 && <p>With more than 14 rows the net is no longer drawn.</p>}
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
            You have added {rows - 1} rows to the first one, and there are still gaps. {n === 6 ? "Whether the table will ever close it does not say." : "With other choices it closes earlier."}
          </p>
        ) : before ? (
          <p>
            The new row is the row {rows}. {fell ? `The rules show that ${fell === 1 ? "one row is" : `${fell} rows are`} the same as an older one: ${merged.slice(-fell).map(([x, y]) => `row ${x} is row ${y}`).join(", ")}. Now the table has ${table.size} rows.` : filled - was > 1 ? `Besides your entry ${filled - was - 1 === 1 ? "one more is found" : `${filled - was - 1} more are found`} from the rules.` : "In this way no further entry is found. Choose another gap."}
          </p>
        ) : (
          <p>
            At the beginning there is only the row 1, and both of its entries are empty. The word <i>ab</i> leads from it back to it. So <i>a</i> and <i>b</i>² lead from it to the same row.
          </p>
        )}
      </div>
    </>
  );
}
