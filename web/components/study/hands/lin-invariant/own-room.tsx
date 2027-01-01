"use client";

import { Choose, Scrub, kept, signed } from "../kit";
import { and } from "../lin-shared/parts";
import { Exact } from "../lin-shared/written";
import { ofOperator, exact } from "../lin-shared/poly";
import { Polynomial } from "../lin-shared/written";
import { count, once } from "./room";
import "./invariant.css";

const GIVEN = [
  { name: "three numbers", a: [[1, 1, 0], [0, 2, 1], [0, 0, 3]] },
  { name: "one twice, enough room", a: [[2, 0, 1], [0, 2, 1], [0, 0, 3]] },
  { name: "one twice, too little", a: [[2, 1, 0], [0, 2, 0], [0, 0, 3]] },
  { name: "one three times", a: [[1, 1, 0], [0, 1, 1], [0, 0, 1]] },
];
const own = kept({ a: GIVEN[0].a });

/** A triangular matrix of the reader's own: is there room for a basis of eigenvectors? With `equation` the same is decided by one product. */
export default function OwnRoom({ show = "count" }: { show?: "count" | "equation" }) {
  const { a } = own.use();
  const all = count(a);
  const sum = all.reduce((s, o) => s + o.d, 0);
  const good = sum === 3;
  const f = ofOperator(exact(a));
  return (
    <>
      <p>{show === "count" ? "Pull at the numbers. Or begin with" : "Your matrix is still here. Now multiply. Or begin with"}</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.a.join(";") === a.join(";"))} on={(i) => own.set({ a: GIVEN[i].a })} label="A matrix to begin with" />
      <div className="duo duo--even">
        <div>
          <span className="tab tab--own" style={{ "--cols": 3 } as React.CSSProperties}>
            {a.flatMap((r, i) =>
              r.map((v, j) => (
                <span key={`${i}${j}`}>{i > j ? 0 : <Scrub value={v} min={-4} max={4} px={20} label={`Row ${i + 1}, column ${j + 1}`} on={(n) => own.set({ a: a.map((s, k) => (k === i ? s.map((o, l) => (l === j ? n : o)) : s)) })} />}</span>
              )),
            )}
          </span>
          {show === "equation" && (
            <p className="product">
              {all.map(({ l }) => (
                <span key={l}>
                  {l ? (
                    <>
                      (<i>T</i> {l < 0 ? "+" : "−"} {Math.abs(l)})
                    </>
                  ) : (
                    <i>T</i>
                  )}
                </span>
              ))}{" "}
              = <Exact of={once(a)} />
            </p>
          )}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": show === "count" ? "13em" : "10em" } as React.CSSProperties}>
          <p className="big">{good ? "There is a basis of eigenvectors." : "There is no basis of eigenvectors."}</p>
          {show === "count" ? (
            <>
              {all.map(({ l, m, d }) => (
                <p key={l}>
                  The number {signed(l)} is a root {["", "once", "twice", "three times"][m]}, and its eigenspace has dimension {d}.
                </p>
              ))}
              <p>
                {all.length > 1 ? <>Together this is {all.map((o) => o.d).join(" + ")} = {sum}{good ? ", as many as we need." : ", and we need 3."}</> : good ? "This is all of the space." : "We need 3."}
              </p>
            </>
          ) : (
            <>
              <p>
                {good ? "Each factor once is enough: the product is 0." : "Each factor occurs once, and the product is not 0."} The shortest equation is <Polynomial of={f} /> = 0
                {good ? "." : ", and in it a factor occurs again."}
              </p>
              <p>{and(all.map((o) => signed(o.l)))} {all.length > 1 ? "are the eigenvalues" : "is the only eigenvalue"}.</p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
