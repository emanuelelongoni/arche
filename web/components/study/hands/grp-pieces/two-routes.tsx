"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { GROUPS, table, type Route } from "./series";
import "./pieces.css";

const down = (r: Route) => r.groups.slice(1, -1).map((g) => g.size).join(", ");
const tag = (r: Route, all: Route[]) => (new Set(all.map(down)).size < all.length ? r.names.slice(1, -1).join(" > ") : down(r));

/** Two complete routes through one group, and the table of what is lost at each place. */
export default function TwoRoutes() {
  const [g, setG] = useState(0);
  const [[i, j], set] = useState([0, 1]);
  const [at, look] = useState<[number, number] | null>(null);
  const { routes } = GROUPS[g];
  const [a, b] = [routes[i], routes[j]];
  const { d, q } = table(a.groups, b.groups);
  const names = routes.map((r) => tag(r, routes));
  const [u, v] = at ?? [0, 0];
  return (
    <>
      <Choose names={GROUPS.map((x) => x.name)} at={g} on={(n) => (setG(n), set([0, 1]), look(null))} label="Group" />
      <div className="routes">
        <p>First route, downwards</p>
        <Choose names={names} at={i} on={(n) => (set([n, j]), look(null))} label="First route" />
        <p>Second route, to the right</p>
        <Choose names={names} at={j} on={(n) => (set([i, n]), look(null))} label="Second route" />
      </div>
      <div className="routes__wide">
        <table className="places">
          <thead>
            <tr>
              <th />
              {b.names.slice(1).map((n, k) => (
                <th key={k} scope="col">
                  to {n}
                </th>
              ))}
            </tr>
          </thead>
          <tbody>
            {q.map((row, x) => (
              <tr key={x}>
                <th scope="row">
                  to {a.names[x + 1]}
                </th>
                {row.map((n, y) => (
                  <td key={y}>
                    <button type="button" data-full={n > 1 || undefined} aria-pressed={at !== null && u === x && v === y} aria-label={`Row ${x + 1}, column ${y + 1}: ${n}`} onClick={() => look([x, y])}>
                      {n}
                    </button>
                  </td>
                ))}
              </tr>
            ))}
          </tbody>
        </table>
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "4.6em" } as React.CSSProperties}>
        {at ? (
          <p>
            Before the two steps, {a.names[u]} and {b.names[v]} have {d[u][v]} {d[u][v] === 1 ? "element" : "elements"} in common. Going down leaves {d[u + 1][v]}, going right {d[u][v + 1]}, and together these make a group with {(d[u + 1][v] * d[u][v + 1]) / d[u + 1][v + 1]}. So the quotient has {q[u][v]}.
          </p>
        ) : (
          <p>Touch a place to see how its number is found.</p>
        )}
      </div>
    </>
  );
}
