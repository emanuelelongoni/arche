"use client";

import { ONE, ROOTS, degree, minimal, poly, power, said, same, sum, times, type Four } from "../fld-shared/four";
import { PullFour, ownFour } from "../fld-shared/own-four";
import { signed } from "../kit";
import { raised } from "../fld-shared/raised";
import "../fld-shared/tables.css";

const own = ownFour([1, 1, 0, 0]);
const GIVEN: { name: string; a: Four }[] = [
  { name: "1 + √2", a: [1, 1, 0, 0] },
  { name: "√2 + √3", a: [0, 1, 1, 0] },
  { name: "1 + √2 + √6", a: [1, 1, 0, 1] },
  { name: "3", a: [3, 0, 0, 0] },
];
const BASIS: Four[] = [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]];
/** √d for the field that a number of degree 2 generates. */
const root = (a: Four) => ROOTS[a.findIndex((n, i) => i > 0 && n)];

function Table({ rows, head, names, last }: { rows: Four[]; head: string; names: string[]; last?: boolean }) {
  return (
    <table className="coords">
      <thead>
        <tr>
          <th>{head}</th>
          {ROOTS.map((r) => (
            <th key={r}>{r || 1}</th>
          ))}
        </tr>
      </thead>
      <tbody>
        {rows.map((r, i) => (
          <tr key={i} data-last={(last && i === rows.length - 1) || undefined}>
            <th>{raised(names[i])}</th>
            {r.map((n, j) => (
              <td key={j}>{signed(n)}</td>
            ))}
          </tr>
        ))}
      </tbody>
    </table>
  );
}

/** The reader's own number c: the first of its powers that depends on those before it (`powers`), and the matrix of multiplication by it (`matrix`). */
export default function OwnPowers({ show = "powers" }: { show?: "powers" | "matrix" }) {
  const { a } = own.use();
  const d = degree(a);
  const f = minimal(a);
  const powers = [ONE];
  while (powers.length <= d) powers.push(times(powers.at(-1)!, a));
  const names = (x: string) => f.map((_, i) => (i ? power(x, i) : x === "c" ? "1" : ""));
  const rest = f.slice(0, -1).map((n) => -n);
  const isZero = same(a, [0, 0, 0, 0]);
  return (
    <>
      <PullFour own={own} max={4} given={GIVEN} before={show === "powers" ? "Let c be" : "Your number c is still"}>
        {show === "powers" ? "Its powers are written down until one of them depends on those before it." : ""}
      </PullFour>
      <div className="duo duo--even">
        {show === "powers" ? <Table rows={powers} head="" names={names("c")} last /> : <Table rows={BASIS.map((b) => times(a, b))} head="c times" names={["1", ...ROOTS.slice(1)]} />}
        <div className="duo__say" aria-live="polite" style={{ "--say": show === "powers" ? "11em" : "12em" } as React.CSSProperties}>
          {show === "powers" ? (
            <>
              <p className="lab">the last row says</p>
              <p className="big">
                {raised(`${names("c")[d]} = ${sum([...rest].reverse(), rest.map((_, i) => power("c", d - 1 - i)))}`)}
              </p>
              <p>
                {d === 4
                  ? "The first four rows are independent, and there is no room for a fifth. So c has degree 4, and it generates the whole field."
                  : d === 2
                    ? `Two rows were enough. All powers of c stay in the field of ${root(a)}, and there is room for two only. The degree is 2.`
                    : isZero
                      ? "The first power is 0 already. The equation is X = 0, of degree 1."
                      : "Already the second row is a multiple of the first. A rational number has degree 1."}
              </p>
              <p className="keep">
                Minimal polynomial: <i>{raised(poly(f))}</i>
              </p>
            </>
          ) : (
            <>
              <p className="lab">each line of the table is a column of the matrix</p>
              <p className="big">
                χ = {raised(d === 4 ? poly(f) : isZero ? "X⁴" : `(${poly(f)})${d === 2 ? "²" : "⁴"}`)}
              </p>
              <p>
                {d === 4
                  ? "Your number has degree 4. The space is one copy of ℚ(c), and χ is the minimal polynomial itself."
                  : d === 2
                    ? `Your number has degree 2. The space is two copies of ℚ(c), and each contributes the factor ${poly(f)}. The shortest equation is this factor alone.`
                    : `Your number is rational. The space is four copies of ℚ, and in each c multiplies by ${said(a)}. The recipe gives an equation four times as long as necessary.`}
              </p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
