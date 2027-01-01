"use client";

import { Choose, Scrub, kept, signed } from "../kit";
import { Mat, Say } from "../ring-shared/parts";
import { fraction } from "./tables";

/** The reader's own column u and row v, of three numbers each. */
const own = kept({ u: [1, 1, 1], v: [-1, -1, -1] });
const GIVEN = [
  { name: "the opening, with three rows", u: [1, 1, 1], v: [-1, -1, -1] },
  { name: "one changed entry", u: [0, 1, 0], v: [0, 0, 3] },
  { name: "no inverse", u: [1, 2, 0], v: [1, 0, 3] },
];
const I = [0, 1, 2];

/** A column times a row, and the row times the column. First the inverse of 1 − uv (`inverse`), then what uv does to the plane of x with vx = 0 and to u (`lines`). */
export default function OwnPair({ show = "inverse" }: { show?: "inverse" | "lines" }) {
  const { u, v } = own.use();
  const small = I.reduce((s, i) => s + v[i] * u[i], 0);
  const put = (key: "u" | "v", i: number) => (x: number) => own.set({ [key]: own.now()[key].map((y, k) => (k === i ? x : y)) });
  const pull = (key: "u" | "v") => I.map((i) => <Scrub key={i} value={own.now()[key][i]} min={-4} max={4} px={18} label={`Entry ${i + 1} of ${key}`} on={put(key, i)} />);
  const [us, vs] = [pull("u"), pull("v")];
  const none = u.every((x) => !x) || v.every((x) => !x);
  const big = u.map((x) => v.map((y) => x * y));
  const names = (k: number) => (k ? signed(k) : "0");
  return (
    <>
      <p>{show === "inverse" ? "Pull the numbers of the column u and of the row v." : "Your column and your row again."}</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.u.join() === u.join() && g.v.join() === v.join())} on={(i) => own.set({ u: GIVEN[i].u, v: GIVEN[i].v })} label="A pair to begin with" />
      <div className="ringline">
        <span>
          <i>u</i> = <Mat rows={us.map((x) => [x])} />
        </span>
        <span>
          <i>v</i> = <Mat rows={[vs]} />
        </span>
        <span>
          <i>uv</i> = <Mat rows={big.map((r) => r.map(names))} label={`uv with the rows ${big.map((r) => r.join(" ")).join("; ")}`} />
        </span>
        <span>
          <i>vu</i> = <b>{names(small)}</b>
        </span>
      </div>
      {show === "inverse" ? (
        <>
          <div className="ringline">
            <span>
              1 − <i>uv</i> = <Mat rows={big.map((r, i) => r.map((x, j) => names(Number(i === j) - x)))} />
            </span>
            {small !== 1 && (
              <span>
                its inverse = <Mat rows={big.map((r, i) => r.map((x, j) => fraction(x + (i === j ? 1 - small : 0), 1 - small)))} />
              </span>
            )}
          </div>
          <Say high="6.5em">
            <p className="big">
              1 − <i>vu</i> = {names(1 - small)}. {small === 1 ? "This has no inverse, and neither has 1 − uv." : `This has the inverse ${fraction(1, 1 - small)}, and so 1 − uv has one too.`}
            </p>
            <p>
              {small === 1
                ? `The large matrix sends u to u − u(vu) = 0, and u is not 0.`
                : none
                  ? "Here uv = 0, so the large matrix is 1 and is its own inverse."
                  : `The formula says 1 + u · ${fraction(1, 1 - small)} · v. Multiply a row of the one matrix by a column of the other, and check it.`}
            </p>
          </Say>
        </>
      ) : (
        <Say high="7em">
          <p className="big">
            {none ? "Your uv is 0 and sends everything to 0." : small ? `The eigenvalues of your uv are 0 and ${names(small)}.` : "Your uv has only the eigenvalue 0."}
          </p>
          <p>
            {!none && `It sends u to u(vu), which is ${small ? `${names(small)} times u` : "0, because vu = 0"}. And it sends every x with vx = 0 to 0. `}
            {small ? `In the other order there is only the number ${names(small)}. So the two share this eigenvalue, and 0 belongs to uv alone.` : "In the other order there is only the number 0. No number other than 0 is an eigenvalue of either."}
          </p>
        </Say>
      )}
    </>
  );
}
