"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { dec } from "../numbers";
import { start } from "./orders";
import "./series.css";

const [L, S] = [40, 1700];

/** The amounts of the head start, laid end to end. They become tiny and many, and do they melt away together? */
export default function HeadStart() {
  const [n, setN] = useState(3);
  const [kind, setKind] = useState(0);
  const amounts = start(n, kind + 1);
  const sum = amounts.reduce((a, b) => a + b, 0);
  let x = L;
  const X = (v: number) => L + v * S;
  return (
    <>
      <p>
        Your friend has made <Scrub value={n} min={1} max={100} px={6} label="The number of rounds" on={setN} /> {n === 1 ? "round" : "rounds"}. Here are the amounts of the head start, laid end to end.
      </p>
      <Choose names={["payments 1, ½, ⅓, ¼, …", "payments 1, ¼, ⅑, 1/16, …"]} at={kind} on={setKind} label="The payments" />
      <svg viewBox="0 0 960 170" className="art" role="img" aria-label={`${n} amounts, together ${dec(sum, 4)}`}>
        <path className="axis" d={`M${L} 120H930`} />
        {amounts.map((a, j) => {
          const at = x;
          x += a * S;
          return <rect key={j} className="amount" x={at} y={60} width={a * S} height={44} />;
        })}
        <path className="guide" d={`M${X(0.25)} 30V120M${X(0.5)} 30V120`} />
        <text x={X(0)} y={156} textAnchor="middle">0</text>
        <text x={X(0.25)} y={156} textAnchor="middle">0.25</text>
        <text x={X(0.5)} y={156} textAnchor="middle">0.5</text>
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "8em" } as React.CSSProperties}>
        <p>
          {n === 1 ? "One amount" : `${n} amounts`}, the largest {dec(amounts[0], 5)}.
        </p>
        <p className="big">Together they are worth {dec(sum, 4)}.</p>
        <p>{kind === 0 ? "Each single one goes to 0, but there are more and more. The head start stays above a quarter." : "Here the sizes of the payments have a finite sum. There are as many amounts as before, but the head start melts away."}</p>
      </div>
    </>
  );
}
