"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { remainders, step, type Multiple } from "./squares";
import "./squares.css";

const minus = (n: number) => String(n).replace("-", "−");

/** The descent from a multiple of a prime. The reader chooses the remainders, and sees whether the multiple falls. */
export default function Stairs({ starts }: { starts: { name: string; from: Multiple }[] }) {
  const [c, choose] = useState(0);
  const [lines, setLines] = useState<Multiple[]>([starts[0].from]);
  const [pick, setPick] = useState<number[]>([]);
  const begin = (i: number) => (choose(i), setLines([starts[i].from]), setPick([]));
  const now = lines[lines.length - 1];
  const all = now.x.map((x) => remainders(x, now.m));
  const u = all.map((r, i) => r[pick[i] ?? 0]);
  const next = u.reduce((n, r) => n + r * r, 0) / now.m;
  const most = Math.max(...lines.map((v) => v.m));
  return (
    <>
      <Choose names={starts.map((v) => v.name)} at={c} on={begin} label="The number to reach" />
      <ol className="sq__stairs">
        {lines.map((v, i) => (
          <li key={i}>
            <i style={{ width: `${Math.max(1.5, (100 * v.m) / most)}%` }} />
            {v.x.map((x) => `${x}²`).join(" + ")} = <b>{v.m}</b> · {v.p}
          </li>
        ))}
      </ol>
      {now.m === 1 ? (
        <p aria-live="polite">
          Done: {now.p} = {now.x.map((x) => `${x}²`).join(" + ")}.
        </p>
      ) : (
        <>
          <p>Remainders modulo {now.m}. For each number choose one:</p>
          <div className="sq__rests">
            {all.map((r, i) => (
              <Choose key={i} names={r.map(minus)} at={pick[i] ?? 0} on={(j) => setPick(all.map((_, k) => (k === i ? j : (pick[k] ?? 0))))} label={`Remainder of ${now.x[i]} modulo ${now.m}`} />
            ))}
          </div>
          <p aria-live="polite">
            The sum of their squares is {next * now.m} = {next} · {now.m}. So the new multiple is {next}
            {next === 0 ? ", and everything is lost." : next < now.m ? ", smaller than before." : next === now.m ? ", as large as before." : ", larger than before."}
          </p>
        </>
      )}
      <div className="choose">
        <button type="button" disabled={now.m === 1 || next === 0 || lines.length > 9} onClick={() => (setLines([...lines, step(now, u)]), setPick([]))}>
          Do the step
        </button>
        <button type="button" onClick={() => begin(c)}>
          Begin again
        </button>
      </div>
    </>
  );
}
