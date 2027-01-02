"use client";

import { Choose, Scrub, kept } from "../kit";
import { listed, ways } from "../grp-shared/board";
import { LINES, type Matrix, PAIRINGS, type Vector, det, lines, orderOf, pairings, send, slides } from "./plane";
import "./own-matrix.css";

const GIVEN: { name: string; m: Matrix }[] = [
  { name: "the slide s", m: [1, 1, 0, 1] },
  { name: "a quarter turn", m: [0, -1, 1, 0] },
  { name: "exchange x and y", m: [0, 1, 1, 0] },
  { name: "one of order 8", m: [1, 1, 1, 0] },
];
const own = kept<{ m: Matrix }>({ m: GIVEN[1].m });
const ENTRY = ["first row, first column", "first row, second column", "second row, first column", "second row, second column"];
const POINTS = [-1, 0, 1].flatMap((x) => [-1, 0, 1].map((y): Vector => [x, y]));
const SHORT = LINES.map((l) => l.name.replace("the ", ""));
const STEP = 88;

/** The nine points with the four lines through 0; `to` says where each line stands. */
function Plane({ x, name, to, ends }: { x: number; name: string; to: number[]; ends: Vector[] }) {
  return (
    <g transform={`translate(${x} 130)`}>
      {to.map((j, i) => {
        const [a, b] = LINES[j].along;
        const k = STEP * 1.28;
        return <path key={i} className={`line-${i}`} d={`M${-a * k} ${b * k}L${a * k} ${-b * k}`} />;
      })}
      {POINTS.map(([a, b]) => (
        <circle key={`${a},${b}`} className="grid" cx={a * STEP} cy={-b * STEP} r={5} />
      ))}
      {ends.map(([a, b], i) => (
        <circle key={i} className={i ? "two" : "one"} cx={a * STEP} cy={-b * STEP} r={10} />
      ))}
      <text y={152}>{name}</text>
    </g>
  );
}

/** The reader's own invertible matrix: how it moves the lines, or the ways to pair them. */
export default function OwnMatrix({ show = "lines" }: { show?: "lines" | "pairs" }) {
  const { m } = own.use();
  const good = det(m) !== 0;
  const to = good ? lines(m) : [0, 1, 2, 3];
  const still = to.flatMap((j, i) => (i === j ? [i] : []));
  const pairs = good ? pairings(to) : [];
  const kept3 = pairs.flatMap((j, i) => (i === j ? [i] : []));
  const n = good ? orderOf(m) : 0;
  const slide = good && n > 1 ? slides(m) : -1;
  const said = (i: number) => PAIRINGS[i].map((q) => q.map((j) => SHORT[j]).join(" with ")).join(", ");
  const path = ways(to).replace(/\d/g, (d) => SHORT[+d - 1]);
  return (
    <>
      <p>
        {show === "lines" ? "Choose a matrix. On the left the four lines, on the right where it carries them." : "Your matrix again. Now watch which lines it leaves together."}
      </p>
      <Choose names={GIVEN.map((x) => x.name)} at={GIVEN.findIndex((x) => x.m.join() === m.join())} on={(i) => own.set({ m: GIVEN[i].m })} label="A matrix to begin with" />
      <div className="duo">
        <svg viewBox="0 0 560 300" className="art art--square planes" role="img" aria-label={good ? `The lines: ${path}.` : "This matrix is not invertible."}>
          <Plane x={138} name="before" to={[0, 1, 2, 3]} ends={[[1, 0], [0, 1]]} />
          {good && <Plane x={422} name="after" to={to} ends={[send(m, [1, 0]), send(m, [0, 1])]} />}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
          <p className="big">
            <span className="matrix2">
              {m.map((x, i) => (
                <Scrub key={i} value={x} min={-1} max={1} px={24} label={`Entry in the ${ENTRY[i]}`} on={(v) => own.set({ m: m.map((y, j) => (j === i ? v : y)) as Matrix })} />
              ))}
            </span>
          </p>
          {!good ? (
            <>
              <p className="big">Not invertible.</p>
              <p>The two columns lie on one line, and the whole plane goes there. Such a matrix is not in the group.</p>
            </>
          ) : show === "lines" ? (
            <>
              <p className="big">{still.length === 4 ? "Every line stays." : `${path[0].toUpperCase()}${path.slice(1)}.`}</p>
              <p>
                {n === 1
                  ? "This is the identity. It lies in all four subgroups of slides."
                  : slide >= 0
                    ? `It is a slide along ${LINES[slide].name} line, of order 3. It lies in the subgroup of this line, and in no other.`
                    : still.length === 4
                      ? "This is the identity times −1. It commutes with everything, and so it moves no subgroup of slides."
                      : `It has order ${n}, and it is not a slide.${n % 3 ? "" : " It is one, times −1."}`}
              </p>
              {still.length < 4 && (
                <p>
                  Under conjugation the subgroups of slides move in the same way. {still.length ? `It normalises only ${still.length === 1 ? "that" : "those"} of ${listed(still.map((i) => LINES[i].name))} line.` : "It normalises none of the four."}
                </p>
              )}
            </>
          ) : (
            <>
              <p className="big">{kept3.length === 3 ? "All three pairings stay." : kept3.length ? "One pairing stays." : "No pairing stays."}</p>
              <p>
                {kept3.length === 3
                  ? "So the matrix lies in all three Sylow subgroups for the prime 2."
                  : kept3.length
                    ? `It is ${said(kept3[0])}. So the matrix lies in the one Sylow subgroup of this pairing, and exchanges the other two.`
                    : "The three go round. So the matrix lies in none of the three Sylow subgroups for the prime 2."}
              </p>
              <p>
                Its order is {n}. {n % 3 ? (n === 1 ? "" : "This is a power of 2, and some pairing has to stay, since there are three.") : "3 divides this, and 3 does not divide 16."}
              </p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
