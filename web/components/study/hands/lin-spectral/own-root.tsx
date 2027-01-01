"use client";

import { Choose, Scrub, kept } from "../kit";
import { Within, say } from "../lin-det/parts";
import { Whole } from "../lin-nearest/parts";
import { Sheet, to, type P2 } from "../lin-shared/sheet";
import "../lin-svd/own-map.css";
import { short as n } from "../lin-svd/short";
import { send, unit } from "../lin-svd/plane";
import { axes, below, root, through, times, wide, type Sym } from "./plane2";
import "./own-root.css";

export const Square = ({ of: { a, b, c } }: { of: Sym }) => (
  <span className="mat">
    {[a, b, b, c].map((x, i) => (
      <span key={i}>{n(x)}</span>
    ))}
  </span>
);
/** The square roots of the two eigenvalues, the direction of the first axis, and the two signs. */
const own = kept({ r: 3, s: 1, at: 45, p: 1, q: 1 });
const S = 22;
const ROUND = Array.from({ length: 121 }, (_, i) => unit(i * 3) as P2);

/** The roots of the reader's own positive matrix (`roots`), or two matrices to be compared (`order`). */
export default function OwnRoot({ show = "roots" }: { show?: "roots" | "order" }) {
  return show === "roots" ? <Roots /> : <Order />;
}

function Roots() {
  const { r, s, at, p, q } = own.use();
  const [e, f] = [unit(at), unit(at + 90)];
  const from = (x: number, y: number): Sym => ({ a: x * e[0] * e[0] + y * f[0] * f[0], b: x * e[0] * e[1] + y * f[0] * f[1], c: x * e[1] * e[1] + y * f[1] * f[1] });
  const [T, R] = [from(r * r, s * s), from(p * r, q * s)];
  const curve = (m: Sym | null) => `M${ROUND.map((u) => to(m ? (send(wide(m), u) as P2) : u, S)).join("L")}`;
  const v = unit(at + 28) as P2;
  const [Rv, Tv] = [send(wide(R), v) as P2, send(wide(T), v) as P2];
  const good = p * r >= 0 && q * s >= 0;
  const odd = !good && r === s && r > 0 && p !== q;
  const many = r === s ? (r ? null : 1) : r && s ? 4 : 2;
  const sign = (k: "p" | "q", value: number, size: number, name: string) => <Choose names={[`+${size}`, `−${size}`]} at={value > 0 ? 0 : 1} on={(i) => own.set({ [k]: i ? -1 : 1 })} label={name} />;
  return (
    <>
      <p>
        <i>T</i> stretches the green axis by <Scrub value={r} min={0} max={3} px={24} label="Eigenvalue on the first axis" show={(k) => k * k} on={(r) => own.set({ r })} /> and the other one by <Scrub value={s} min={0} max={3} px={24} label="Eigenvalue on the second axis" show={(k) => k * k} on={(s) => own.set({ s })} />. Turn the axes: <Scrub value={at} min={0} max={90} step={5} px={8} label="Direction of the axes" show={(k) => `${k}°`} on={(at) => own.set({ at })} />
      </p>
      <div className="duo">
        <Sheet s={S} label="The unit circle and its images under R and under T">
          <Within>
            <Whole d={e as P2} s={S} kind="own-line" />
            <Whole d={f as P2} s={S} kind="perp-line" />
            <path className="rings" d={curve(null)} />
            <path className="rings rings-1" d={curve(R)} />
            <path className="rings rings-2" d={curve(T)} />
            <path className="hops" d={`M${to(v, S)}L${to(Rv, S)}L${to(Tv, S)}`} />
          </Within>
          {[v, Rv, Tv].map((x, i) => {
            const [cx, cy] = to(x, S).split(" ");
            return <circle key={i} className={`hops__stop hops__stop-${i}`} cx={cx} cy={cy} r={7} />;
          })}
        </Sheet>
        <div className="duo__say" aria-live="polite" style={{ "--say": "17em" } as React.CSSProperties}>
          <div className="turns__set">
            <p>
              On its axes <i>R</i> multiplies by
            </p>
            {sign("p", p, r, "What R does on the first axis")}
            {sign("q", q, s, "What R does on the second axis")}
          </div>
          <p>
            <i>R</i> = <Square of={R} /> &ensp; <i>R</i>² = <i>T</i> = <Square of={T} />
          </p>
          <p className="big">{good ? "This is the positive root." : odd ? "A root, and one of infinitely many." : "A root, but not the positive one."}</p>
          <p>
            {odd
              ? say("*T* is the same for every direction of the axes. Turn them, and *R* changes while *T* stays.")
              : many === null
                ? say(`*T* is ${r * r} times the identity. ${good ? "In all directions of the axes the positive root is the same." : "This root does not depend on the axes. Change one sign only, and it will."}`)
                : many === 1
                  ? say("*T* = 0. Then the signs do not matter, and 0 is the only self-adjoint root.")
                  : `${many === 4 ? "Four" : "Two"} choices of signs give ${many === 4 ? "four" : "two"} self-adjoint roots. One of them is positive.`}
          </p>
        </div>
      </div>
    </>
  );
}

const PAIRS: { name: string; A: Sym; d: Sym }[] = [
  { name: "the example", A: { a: 1, b: 0, c: 0 }, d: { a: 1, b: 1, c: 1 } },
  { name: "on common axes", A: { a: 1, b: 0, c: 2 }, d: { a: 2, b: 0, c: 1 } },
  { name: "added in one direction", A: { a: 2, b: -1, c: 1 }, d: { a: 0, b: 0, c: 2 } },
];
const pair = kept({ A: PAIRS[0].A, d: PAIRS[0].d });
/** The value of ⟨Mv, v⟩ in all directions, drawn as the curve on which it is 1. */
function Order() {
  const { A, d } = pair.use();
  const B: Sym = { a: A.a + d.a, b: A.b + d.b, c: A.c + d.c };
  const zero: Sym = { a: 0, b: 0, c: 0 };
  const ok = below(zero, A) && below(A, B);
  const sq = (m: Sym) => {
    const x = times(wide(m), wide(m));
    return { a: x.a, b: x.b, c: x.d };
  };
  const [A2, B2, A1, B1] = [sq(A), sq(B), root(A), root(B)];
  const kept2 = below(A2, B2);
  const low = axes(through({ a: B2.a - A2.a, b: B2.b - A2.b, c: B2.c - A2.c }, (x) => x));
  const v = unit(low.at + 90);
  const same = Math.abs(A.a * B.b + A.b * B.c - (A.b * B.a + A.c * B.b)) < 1e-9;
  const cell = (which: "A" | "d", k: keyof Sym) => <Scrub value={(which === "A" ? A : d)[k]} min={k === "b" ? -3 : 0} max={k === "b" ? 3 : 4} px={18} label={`${which === "A" ? "A" : "What is added"}: ${k === "a" ? "first" : k === "c" ? "last" : "middle"} entry`} on={(x) => pair.set({ [which]: { ...(which === "A" ? A : d), [k]: x } })} />;
  const mat = (which: "A" | "d") => (
    <span className="mat">
      {cell(which, "a")}
      {cell(which, "b")}
      <span>{n((which === "A" ? A : d).b)}</span>
      {cell(which, "c")}
    </span>
  );
  return (
    <>
      <p>
        <i>A</i> = {mat("A")} &ensp; <i>B</i> = <i>A</i> + {mat("d")}. Or begin with
      </p>
      <Choose names={PAIRS.map((g) => g.name)} at={PAIRS.findIndex((g) => JSON.stringify([g.A, g.d]) === JSON.stringify([A, d]))} on={(i) => pair.set({ A: PAIRS[i].A, d: PAIRS[i].d })} label="Two matrices to begin with" />
      <div className="duo__say" aria-live="polite" style={{ "--say": "14em" } as React.CSSProperties}>
        {!ok ? (
          <>
            <p className="big">{!below(zero, A) ? say("This *A* is not positive.") : say("*A* ≤ *B* does not hold: what is added is not positive.")}</p>
            <p>The theorem on roots says nothing here. A positive matrix of size two has no negative number on the diagonal, and its determinant is at least 0.</p>
          </>
        ) : (
          <>
            <p>
              0 ≤ <i>A</i> ≤ <i>B</i> holds. The roots are <Square of={A1} /> and <Square of={B1} />, and they keep the order. The squares are <Square of={A2} /> and <Square of={B2} />.
            </p>
            <p className="big">{kept2 ? "Here the squares keep the order too." : "The squares do not keep the order."}</p>
            <p>
              {kept2
                ? same
                  ? say("*A* and *B* commute. On common axes one compares numbers, and there squaring does no harm.")
                  : say("*A* and *B* do not commute, so one could not rely on it.")
                : say(`For *v* = (${n(v[0])}, ${n(v[1])}) the value of ⟨(*B*² − *A*²)*v*, *v*⟩ is about ${n(low.small)}. ${below(A1, B1) ? "With *A* and *B* in place of their squares, no direction gives a negative number." : ""}`)}
            </p>
          </>
        )}
      </div>
    </>
  );
}
