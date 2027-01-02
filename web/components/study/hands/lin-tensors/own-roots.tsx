"use client";

import { Fragment } from "react";
import { Choose, Scrub, kept, signed } from "../kit";
import { Table } from "../lin-shared/parts";
import { short } from "../lin-svd/short";
import { characteristic, companion, roots, side, sum, type C } from "./tables";
import { say } from "./said";
import "./own-roots.css";

const GIVEN = [
  { name: "√2 and √3", p: [0, -2], q: [0, -3] },
  { name: "√2 and i", p: [0, -2], q: [0, 1] },
  { name: "√2 twice", p: [0, -2], q: [0, -2] },
  { name: "the golden ratio and a third root of 1", p: [-1, -1], q: [1, 1] },
];
const own = kept({ p: GIVEN[0].p, q: GIVEN[0].q, how: 0 });
const number = ([x, y]: C) => {
  if (Math.abs(y) < 1e-9) return short(x);
  const im = `${Math.abs(Math.abs(y) - 1) < 1e-9 ? "" : short(Math.abs(y))}i`;
  return Math.abs(x) < 1e-9 ? `${y < 0 ? "−" : ""}${im}` : `${short(x)} ${y < 0 ? "−" : "+"} ${im}`;
};
const polynomial = (c: number[]) =>
  c
    .map((k, i) => ({ k, n: c.length - 1 - i }))
    .filter(({ k }) => k)
    .map(({ k, n }, i) => (
      <Fragment key={n}>
        {i ? (k < 0 ? " − " : " + ") : k < 0 && "−"}
        {(Math.abs(k) !== 1 || !n) && Math.abs(k)}
        {n > 0 && <i>t</i>}
        {n > 1 && <sup>{n}</sup>}
      </Fragment>
    ));

/** Two polynomials of the reader's own, their roots in the plane of the complex numbers, and the polynomial for all sums or products. */
export default function OwnRoots() {
  const { p, q, how } = own.use();
  const [A, B] = [companion(p[0], p[1]), companion(q[0], q[1])];
  const M = how ? side(A, B) : sum(A, B);
  const [r, s] = [roots(p[0], p[1]), roots(q[0], q[1])];
  const all = r.flatMap((a) => s.map((b): C => (how ? [a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]] : [a[0] + b[0], a[1] + b[1]])));
  const most = Math.max(1, ...[...r, ...s, ...all].flat().map(Math.abs));
  const S = 170 / most;
  const at = ([x, y]: C) => ({ cx: (240 + x * S).toFixed(1), cy: (200 - y * S).toFixed(1) });
  const field = (which: "p" | "q") => {
    const c = { p, q }[which];
    return (
      <>
        <i>t</i>² + <Scrub value={c[0]} min={-4} max={4} px={18} label={`Coefficient of t in the ${which === "p" ? "first" : "second"} polynomial`} on={(n) => own.set({ [which]: [n, c[1]] })} /> <i>t</i> + <Scrub value={c[1]} min={-6} max={6} px={16} label={`Last coefficient of the ${which === "p" ? "first" : "second"} polynomial`} on={(n) => own.set({ [which]: [c[0], n] })} />
      </>
    );
  };
  return (
    <>
      <p>
        A root <i>α</i> of {field("p")}, and a root <i>β</i> of {field("q")}. Or take
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.p.join() === p.join() && g.q.join() === q.join())} on={(i) => own.set({ p: GIVEN[i].p, q: GIVEN[i].q })} label="Two polynomials to begin with" />
      <div>
        <Choose names={[<>α + β</>, <>αβ</>]} at={how} on={(how) => own.set({ how })} label="What is calculated" />
      </div>
      <div className="duo">
        <svg viewBox="0 0 480 400" className="art art--square" role="img" aria-label={`The results ${all.map(number).join(", ")} in the plane of the complex numbers`}>
          <path className="axis" d="M20 200H460M240 14V386" />
          <circle className="roots__one" cx={240} cy={200} r={S.toFixed(1)} />
          {all.map((z, i) => (
            <circle key={i} className="roots__all" {...at(z)} r={11} />
          ))}
          {r.map((z, i) => (
            <circle key={i} className="roots__a" {...at(z)} r={6} />
          ))}
          {s.map((z, i) => {
            const { cx, cy } = at(z);
            return <path key={i} className="roots__b" d={`M${cx} ${+cy - 9}L${+cx + 9} ${cy}L${cx} ${+cy + 9}L${+cx - 9} ${cy}Z`} />;
          })}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "18em" } as React.CSSProperties}>
          <p>
            <span className="roots__key" /> {say(`*α*: ${r.map(number).join(" and ")}`)}
            <br />
            <span className="roots__key roots__key--b" /> {say(`*β*: ${s.map(number).join(" and ")}`)}
            <br />
            <span className="roots__key roots__key--all" /> {say(`${how ? "*αβ*" : "*α* + *β*"}: ${all.map(number).join(", ")}`)}
          </p>
          <p>
            <i>M</i> = {how ? say("*A* ⊗ *B*") : say("*A* ⊗ 1 + 1 ⊗ *B*")} = <Table of={M.map((x) => x.map(signed))} />
          </p>
          <p className="big">{polynomial(characteristic(M))}</p>
          <p>This is the characteristic polynomial of <i>M</i>. Its coefficients are whole numbers, and its four roots are the rings.</p>
        </div>
      </div>
    </>
  );
}
