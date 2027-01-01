"use client";

import { useState } from "react";
import { Choose, signed } from "../kit";
import { mod, q } from "../lin-shared/exact";
import { roots } from "../lin-shared/poly";
import { OwnTable, Ratio, Triple, and } from "../lin-shared/parts";
import { Polynomial } from "../lin-shared/written";
import { act, det, keptLines, scalar, trace, type V2 } from "./plane";
import "./invariant.css";

const FIELDS = [0, -1, 2, 3, 5, 7];
const upTo = (n: number) => Array.from({ length: n }, (_, i) => i);

/** One matrix, read over the field of the reader's choice. Over the remainders by p they touch a point and see its line and where it goes. */
export default function OwnField() {
  const [m, set] = useState([[0, 1], [-1, 0]]);
  const [p, over] = useState(5);
  const [at, touch] = useState<V2>([1, 1]);
  const [s, d] = [trace(m), det(m)];
  const D = s * s - 4 * d;
  const { exact, text } = roots(s, d);
  const v: V2 = [at[0] % Math.max(p, 1), at[1] % Math.max(p, 1)];
  const w = act(m, v).map((n) => mod(n, p));
  const lines = p > 0 ? keptLines(m, p) : [];
  const factors = [...new Set(lines.map((o) => o.l))].sort((a, b) => a - b);
  const line = p > 0 ? upTo(p).map((k) => v.map((n) => mod(n * k, p)).join()) : [];
  const zero = !v[0] && !v[1];
  const own = lines.find((o) => mod(o.v[0] * v[1] - o.v[1] * v[0], p) === 0);
  const some = scalar(m);
  const real = exact ? <>{exact.length > 1 ? "The eigenvalues are " : "The only eigenvalue is "}{and(exact.map((r, i) => <Ratio key={i} v={r} />))}.</> : text ? <>The eigenvalues are {text}.</> : null;
  return (
    <>
      <p>
        <OwnTable of={m} on={set} />
      </p>
      <Choose names={["real numbers", "complex numbers", "modulo 2", "3", "5", "7"]} at={FIELDS.indexOf(p)} on={(i) => over(FIELDS[i])} label="The numbers" />
      <div className={p > 0 ? "duo duo--even" : undefined}>
        {p > 0 && (
          <div className="points" style={{ "--cols": p } as React.CSSProperties}>
            {upTo(p).map((r) =>
              upTo(p).map((x) => {
                const y = p - 1 - r;
                const here = x === v[0] && y === v[1];
                const there = x === w[0] && y === w[1];
                return (
                  <button key={`${x}${y}`} type="button" aria-label={`Point ${x}, ${y}`} aria-pressed={here} data-line={line.includes(`${x},${y}`) || undefined} data-image={there || undefined} onClick={() => touch([x, y])}>
                    <span />
                  </button>
                );
              }),
            )}
          </div>
        )}
        <div className="duo__say" aria-live="polite" style={{ "--say": p > 0 ? "13em" : "6em" } as React.CSSProperties}>
          <p className="big">
            <Polynomial of={p > 0 ? [q(mod(d, p)), q(mod(-s, p)), q(1)] : [q(d), q(-s), q(1)]} />
          </p>
          {p > 0 ? (
            <>
              <p>
                {!factors.length
                  ? `It has no root modulo ${p}. No line is kept.`
                  : lines.length === p + 1
                    ? `The only root is ${factors[0]}, and all ${p + 1} lines are kept.`
                    : `${factors.length > 1 ? "The roots are" : "The only root is"} ${factors.join(" and ")}. Of the ${p + 1} lines ${lines.length === 1 ? "one is" : `${lines.length} are`} kept.`}
              </p>
              <p>
                You touch <Triple v={v} />. It goes to <Triple v={w} />.{" "}
                {zero ? "The point 0 always stays." : own ? `This is ${own.l} times your point, so its line is kept.` : `This is not on its line (the pale points).${factors.length ? " Look for a line that is kept." : ""}`}
              </p>
            </>
          ) : some ? (
            <p>Every line is kept, over every field.</p>
          ) : D >= 0 ? (
            <p>
              {real} {p < 0 && "The complex numbers add nothing here."}
            </p>
          ) : p ? (
            <p>
              The roots are {s % 2 === 0 && Number.isInteger(Math.sqrt(-D / 4)) ? <>{s !== 0 && `${signed(s / 2)} `}{s ? "+ " : ""}{Math.sqrt(-D / 4) !== 1 && Math.sqrt(-D / 4)}<i>i</i> and {s !== 0 && `${signed(s / 2)} `}− {Math.sqrt(-D / 4) !== 1 && Math.sqrt(-D / 4)}<i>i</i></> : <>½({s !== 0 && `${signed(s)} `}± <i>i</i>√{-D})</>}. Two complex lines are kept.
            </p>
          ) : (
            <p>It has no real root. No line is kept. Take other numbers.</p>
          )}
        </div>
      </div>
    </>
  );
}
