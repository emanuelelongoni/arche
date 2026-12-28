"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { QQ, columns, kernel, q, solve, type Q } from "../lin-shared/exact";
import { Combination, Vector } from "../lin-shared/parts";
import { inWholes } from "../lin-bases/names";
import { stranger, type V3 } from "../lin-dual/equations";

const XYZ = [<i key="x">x</i>, <i key="y">y</i>, <i key="z">z</i>];
const form = (v: number[]) => <Combination of={v.map((n, i) => ({ c: q(n), v: XYZ[i] }))} />;
const change = <T extends number[]>(v: T, i: number, to: number) => v.map((o, k) => (k === i ? to : o)) as T;

function Told() {
  const [t, tell] = useState<V3[]>([[1, 1, 0], [0, 1, 1]]);
  const [s, ask] = useState<V3>([1, 0, -1]);
  const { by, witness } = stranger(t, s);
  const pull = (v: V3, name: string, on: (v: V3) => void) =>
    v.map((n, i) => (
      <span key={i}>
        {i > 0 && " + "}
        <Scrub value={n} min={-5} max={5} px={18} label={`${name}, number at ${"xyz"[i]}`} on={(to) => on(change(v, i, to))} />
        &thinsp;{XYZ[i]}
      </span>
    ));
  const given: { name: string; s: V3 }[] = [
    { name: "x − z", s: [1, 0, -1] },
    { name: "x + y + z", s: [1, 1, 1] },
    { name: "x + 3y + 2z", s: [1, 3, 2] },
  ];
  return (
    <>
      <Choose names={given.map((g) => g.name)} at={given.findIndex((g) => g.s.join() === s.join())} on={(i) => ask(given[i].s)} label="What is asked" />
      <div className="duo duo--even">
        <div className="forms">
          {t.map((v, k) => (
            <p key={k}>
              <span className="lab">you are told</span> {pull(v, `Told ${k + 1}`, (to) => tell(t.map((o, i) => (i === k ? to : o))))}
            </p>
          ))}
          <p>
            <span className="lab">you are asked</span> {pull(s, "Asked", ask)}
          </p>
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "10em" } as React.CSSProperties}>
          {by ? (
            <>
              <p className="big">There is a formula.</p>
              <p>
                The answer is <Combination of={by.map((c, i) => ({ c, v: <i>{["the first number", "the second number"][i]}</i> }))} />
                {!by.some(([n]) => n) && ", whatever you are told"}.
              </p>
              <p>What the two forget, the question forgets as well.</p>
            </>
          ) : (
            <>
              <p className="big">There are two cases that look alike.</p>
              <p>
                For (<i>x</i>, <i>y</i>, <i>z</i>) = (0, 0, 0) and for <Vector v={witness} /> you are told 0 and 0. But the answers are 0 and 1.
              </p>
              <p>So no formula can find it, and no other way either.</p>
            </>
          )}
        </div>
      </div>
    </>
  );
}

function Reach() {
  const [m, set] = useState([[1, 1], [2, 2], [1, 0]]);
  const [b, order] = useState([3, 1]);
  const A = columns(m.map((v) => v.map((n) => q(n))), 2);
  const { x, witness } = solve(QQ, A, b.map((n) => q(n)));
  const free = kernel(QQ, A).map(inWholes);
  const AT = ["a", "b"];
  const pull = (v: number[], name: string, on: (v: number[]) => void) => (
    <span className="triple">
      (
      {v.map((n, i) => (
        <span key={i}>
          {i > 0 && ", "}
          <Scrub value={n} min={-6} max={6} px={18} label={`${name}, number ${i + 1}`} on={(to) => on(change(v, i, to))} />
        </span>
      ))}
      )
    </span>
  );
  return (
    <>
      <p>Three machines, each with a dial. With its dial at 1, a machine makes so much of two substances. What is ordered?</p>
      <div className="duo duo--even">
        <div className="forms">
          {m.map((v, k) => (
            <p key={k}>
              <span className="lab">machine {k + 1}</span> {pull(v, `Machine ${k + 1}`, (to) => set(m.map((o, i) => (i === k ? to : o))))}
            </p>
          ))}
          <p>
            <span className="lab">ordered</span> {pull(b, "Ordered", order)}
          </p>
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as React.CSSProperties}>
          {x ? (
            <>
              <p className="big">It can be made.</p>
              <p>
                Set the dials to <Vector v={x} />.
              </p>
              <p>
                {free.length ? (
                  <>
                    You may add any multiple of {free.map((v, i) => (
                      <span key={i}>
                        {i > 0 && (i === free.length - 1 ? " and of " : ", of ")}
                        <Vector v={v.map((n): Q => q(n))} />
                      </span>
                    ))}: the machines do not notice it.
                  </>
                ) : (
                  "There is no other way."
                )}
              </p>
            </>
          ) : (
            <>
              <p className="big">It cannot be made.</p>
              <p>
                If the amounts are <i>a</i> and <i>b</i>, then <Combination of={witness.map((c, i) => ({ c, v: <i>{AT[i]}</i> }))} /> is 0 for each machine, and so for all that they make together. For the order it is 1.
              </p>
            </>
          )}
        </div>
      </div>
    </>
  );
}

/** Two questions about two linear maps: can the one be computed from what the other tells (`told`), and can it be reached through the other (`reach`)? */
export default function OwnFactor({ show = "told" }: { show?: "told" | "reach" }) {
  return show === "reach" ? <Reach /> : <Told />;
}
