"use client";

import { Choose, Scrub, kept } from "../kit";
import { dec } from "../numbers";
import type { Mat } from "./forms";
import { eigenvalues, parts, radii } from "./roots";
import "./discs.css";

const GIVEN: { name: string; a: Mat }[] = [
  { name: "the first matrix", a: [[10, 2, -3], [1, -7, 4], [2, -3, 6]] },
  { name: "an empty disc", a: [[0, 1, 0], [4, 0, 0], [0, 0, 7]] },
  { name: "symmetric", a: [[10, 1, 0], [1, 4, 1], [0, 1, 0]] },
  { name: "a turn", a: [[1, -5, 0], [5, 1, 0], [1, 1, -8]] },
];
const UNITS = [0.25, 0.5, 1, 2, 4];
const own = kept<{ a: Mat; s: number[]; columns: boolean }>({ a: GIVEN[0].a, s: [2, 2, 2], columns: false });
const n1 = (x: number) => +x.toFixed(1);
const unit = (k: number) => ["¼", "½", "1", "2", "4"][k];
const R = 21;
const X = (v: number) => n1(360 + (v * 340) / R);

/** The reader's own matrix, its discs in the plane of the complex numbers, and its eigenvalues. */
export default function Discs() {
  const { a, s, columns } = own.use();
  const r = radii(a, s.map((k) => UNITS[k]), columns);
  const l = eigenvalues(a).sort((p, q) => q.re - p.re || q.im - p.im);
  const out = r.map((q, i) => l.every((z) => Math.hypot(z.re - a[i][i], z.im) > q + 1e-6));
  const free = r.every((q, i) => Math.abs(a[i][i]) > q + 1e-9);
  const symmetric = a[0][1] === a[1][0] && a[0][2] === a[2][0] && a[1][2] === a[2][1];
  const groups = parts(a, r);
  const put = (i: number, j: number) => (v: number) => own.set({ a: a.map((row, p) => row.map((x, q) => (p === i && q === j ? v : x))) });
  const show = (x: number) => dec(x, Math.abs(x - Math.round(x)) < 1e-6 ? 0 : 2);
  const number = (z: { re: number; im: number }) => (z.im === 0 ? show(z.re) : `${show(z.re)} ${z.im < 0 ? "−" : "+"} ${show(Math.abs(z.im))}i`);
  const empty = out.map((e, i) => (e ? i : -1)).filter((i) => i >= 0);
  return (
    <div className="discs">
      <p>Change the entries, or the units of the three coordinates on the right. The rings are the eigenvalues.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.a.join() === a.join())} on={(i) => own.set({ a: GIVEN[i].a, s: [2, 2, 2] })} label="A matrix to begin with" />
      <div className="discs__m" role="group" aria-label="The matrix and the units">
        {[0, 1, 2].flatMap((i) => [
          ...[0, 1, 2].map((j) => (
            <span key={`${i}${j}`}>
              <Scrub value={a[i][j]} min={-10} max={10} px={14} label={`Entry in row ${i + 1}, column ${j + 1}`} on={put(i, j)} />
            </span>
          )),
          <small key={`s${i}`}>unit</small>,
          <span key={`u${i}`}>
            <Scrub value={s[i]} min={0} max={4} px={22} label={`Unit of coordinate ${i + 1}`} show={unit} on={(v) => own.set({ s: s.map((o, k) => (k === i ? v : o)) })} />
          </span>,
        ])}
      </div>
      <Choose names={["discs of the rows", "discs of the columns"]} at={columns ? 1 : 0} on={(i) => own.set({ columns: i === 1 })} label="Which sums" />
      <svg viewBox="0 0 720 400" className="art" role="img" aria-label={`Discs with the centres ${a.map((x, i) => x[i]).join(", ")} and the radii ${r.map((q) => show(q)).join(", ")}. Eigenvalues ${l.map(number).join(", ")}`}>
        <path className="axis" d="M10 200H710M360 10V390" />
        {r.map((q, i) => (
          <circle key={i} className="discs__one" cx={X(a[i][i])} cy={200} r={Math.max(2.5, n1((q * 340) / R))} />
        ))}
        {l.map((z, i) => (
          <circle key={i} className="dot-b" cx={X(z.re)} cy={n1(200 - (z.im * 340) / R)} r={6} />
        ))}
        <text x={372} y={218}>
          0
        </text>
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7.5em" } as React.CSSProperties}>
        <p className="big">
          Eigenvalues {number(l[0])}, {number(l[1])} and {number(l[2])}
        </p>
        <p>
          The radii are {r.map((q, i) => (i ? (i === 2 ? " and " : ", ") : "") + show(q)).join("")}.{" "}
          {free ? "The point 0 lies in no disc, so the matrix is invertible." : l.some((z) => Math.hypot(z.re, z.im) < 1e-6) ? "The point 0 is an eigenvalue: the matrix is not invertible." : "The point 0 lies in a disc, so these discs do not say whether the matrix is invertible."}{" "}
          {empty.length > 0 && `The disc of ${columns ? "column" : "row"} ${empty.map((i) => i + 1).join(" and of ")} contains no eigenvalue. `}
          {symmetric && groups.length > 1 && `The matrix is symmetric, and the union of the discs has ${groups.length} separate parts. They hold ${groups.map((g) => g.length).join(groups.length === 2 ? " and " : ", ")} eigenvalues.`}
        </p>
      </div>
    </div>
  );
}
