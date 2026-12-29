"use client";

import { useMemo, useState } from "react";
import { Choose } from "../kit";
import { runs } from "./orders";
import "./classification.css";

const PS = [2, 3, 5, 7];
const QS = [2, 3, 5, 7, 11, 13];
const C = ({ n, two }: { n: number; two?: boolean }) => (
  <>
    C<sub>{n}</sub>
    {two && (
      <>
        {" × "}C<sub>{n}</sub>
      </>
    )}
  </>
);

/** The two runs for the reader's own primes. */
export default function Plan() {
  const [{ p, q }, set] = useState({ p: 7, q: 3 });
  const rows = useMemo(() => (p === q ? null : runs(p, q)), [p, q]);
  const names = [
    [<C key="n" n={p * p} />, <C key="h" n={q} />],
    [<C key="n" n={p} two />, <C key="h" n={q} />],
    [<C key="n" n={q} />, <C key="h" n={p * p} />],
    [<C key="n" n={q} />, <C key="h" n={p} two />],
  ];
  const [a, b] = rows ? [rows[0].groups + rows[1].groups, rows[2].groups + rows[3].groups] : [0, 0];
  const most = rows?.reduce((x, y) => (y.homs - y.groups > x.homs - x.groups ? y : x));
  return (
    <>
      <Choose names={PS.map((x) => `p = ${x}`)} at={PS.indexOf(p)} on={(i) => set({ p: PS[i], q })} label="The prime p" />{" "}
      <Choose names={QS.map((x) => `q = ${x}`)} at={QS.indexOf(q)} on={(i) => set({ p, q: QS[i] })} label="The prime q" />
      <div className="counted" role="table" aria-label="The two runs" style={{ "--cols": "1.3fr 1.2fr 1.5fr 1fr" } as React.CSSProperties}>
        <div role="row">
          <span role="columnheader">N</span>
          <span role="columnheader">H</span>
          <span role="columnheader">homomorphisms</span>
          <span role="columnheader">groups</span>
        </div>
        {names.map(([n, h], i) => (
          <div role="row" key={i}>
            <span role="cell">{n}</span>
            <span role="cell">{h}</span>
            <span role="cell">{rows?.[i].homs ?? "·"}</span>
            <span role="cell" data-many={(rows && rows[i].groups > 1) || undefined}>
              {rows?.[i].groups ?? "·"}
            </span>
          </div>
        ))}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
        {rows && most ? (
          <>
            <p className="big">
              Order {p * p * q}: {a + b - 2} groups.
            </p>
            <p>
              The first run finds {a}, the second {b}. The two abelian groups are in both runs, so there are {a} + {b} − 2 groups.
            </p>
            <p>{most.homs > most.groups ? `The renamings do much of the work: in one row they turn ${most.homs} homomorphisms into ${most.groups} groups.` : rows.every((r) => r.homs === 1) ? "In every row there is only the trivial homomorphism. So all groups of this order are abelian." : "Here no two homomorphisms in a row are equivalent."}</p>
          </>
        ) : (
          <>
            <p className="big">The two primes must be different.</p>
            <p>A group of order p³ is its own Sylow p-subgroup. There is no second prime, so the plan, which puts together Sylow subgroups for two primes, does not apply.</p>
          </>
        )}
      </div>
    </>
  );
}
