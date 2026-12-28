"use client";

import { useRef } from "react";
import { Choose, Scrub, kept, signed } from "../kit";
import { Triple } from "../lin-shared/parts";
import { Arrow, CX, CY, Name, Sheet, Tip, type P2 } from "../lin-shared/sheet";
import { area, type Map2 } from "./areas";
import { Slab, Within } from "./parts";
import { clock, column, reach } from "./whole";
import "./own-lattice.css";

const GIVEN: { name: string; a: P2; b: P2 }[] = [
  { name: "the example", a: [3, 1], b: [1, 2] },
  { name: "long and thin", a: [3, 2], b: [4, 3] },
  { name: "a wide one", a: [2, 0], b: [0, 3] },
  { name: "on one line", a: [2, 2], b: [-3, -3] },
];
/** The reader's own two columns, and the right side. */
const own = kept<{ a: P2; b: P2; c: P2 }>({ a: GIVEN[0].a, b: GIVEN[0].b, c: [1, 0] });
const S = 40;
const SPOTS: P2[] = Array.from({ length: 121 }, (_, i) => [(i % 11) - 5, Math.floor(i / 11) - 5]);
const A = ({ n }: { n: 1 | 2 }) => (
  <i>
    a<sub>{n}</sub>
  </i>
);
const divided = (p: number, D: number) => (p % D ? `${Math.abs(D)} does not divide ${signed(p)}` : `${signed(p)} = ${signed(D)} · ${p / D < 0 ? `(${signed(p / D)})` : p / D}`);

function Reached() {
  const svg = useRef<SVGSVGElement>(null);
  const { a, b, c } = own.use();
  const D = area(a, b);
  const [p, q] = [area(c, b), area(a, c)];
  const x = reach(a, b, c);
  const none = !a.some(Boolean) && !b.some(Boolean);
  const [name1, name2] = ["a₁", "a₂"];
  return (
    <>
      <p>
        Pull the two columns and the right side <i>b</i>. The large dots are the right sides that whole numbers reach. Or begin with
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => [g.a, g.b].join() === [a, b].join())} on={(i) => own.set({ a: GIVEN[i].a, b: GIVEN[i].b })} label="Columns to begin with" />
      <div className="duo">
        <Sheet svg={svg} s={S} label={`Whole points, and those that are reached from (${a}) and (${b})`}>
          <Within>
            <Slab v={a} w={b} s={S} kind="a" />
          </Within>
          {SPOTS.map((t) => (
            <circle key={t.join()} cx={CX + t[0] * S} cy={CY - t[1] * S} r={reach(a, b, t) ? 6 : 2} className={reach(a, b, t) ? "spot spot--on" : "spot"} />
          ))}
          <Arrow v={a} s={S} kind="a" />
          <Arrow v={b} s={S} kind="a" />
          <Name v={a} s={S}>
            {name1}
          </Name>
          <Name v={b} s={S}>
            {name2}
          </Name>
          <Name v={c} s={S}>
            b
          </Name>
          <Tip svg={svg} v={a} s={S} kind="a" name="The first column" on={(a) => own.set({ a })} />
          <Tip svg={svg} v={b} s={S} kind="a" name="The second column" on={(b) => own.set({ b })} />
          <Tip svg={svg} v={c} s={S} kind="b" name="The right side b" on={(c) => own.set({ c })} />
        </Sheet>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
          <p className="big">
            det <i>A</i> = {signed(D)}. {Math.abs(D) > 1 ? `One in ${Math.abs(D)} is reached.` : D ? "Every right side is reached." : none ? "Only 0 is reached." : "Only points of one line are reached."}
          </p>
          {D ? (
            <p>
              For <i>b</i> = <Triple v={c} />: det(<i>b</i>, <A n={2} />) = {signed(p)} = {signed(D)} · <i>x</i> and det(<A n={1} />, <i>b</i>) = {signed(q)} = {signed(D)} · <i>y</i>.{" "}
              {x ? (
                <>
                  So <i>x</i> = {signed(x[0])} and <i>y</i> = {signed(x[1])}.
                </>
              ) : (
                <>
                  But {divided(p % D ? p : q, D)}. So <i>x</i> and <i>y</i> are not both whole.
                </>
              )}
            </p>
          ) : (
            <p>
              For <i>b</i> = <Triple v={c} /> the two determinants are {signed(p)} and {signed(q)}, and they should be 0 · <i>x</i> and 0 · <i>y</i>.{" "}
              {p || q ? (
                "So nothing solves the equations, not even fractions."
              ) : x ? (
                <>
                  This says nothing about <i>x</i> and <i>y</i>. One solution is <i>x</i> = {signed(x[0])}, <i>y</i> = {signed(x[1])}, and there are others.
                </>
              ) : (
                <>
                  This says nothing about <i>x</i> and <i>y</i>. {none ? "But the only sum is 0." : "There are no whole solutions here."}
                </>
              )}
            </p>
          )}
          {Math.abs(D) === 1 && <p>The parallelogram has the area 1, however long it is. Among the whole points it contains only its corners.</p>}
        </div>
      </div>
    </>
  );
}

const ring = kept({ n: 5 });
function Clock() {
  const { a, b } = own.use();
  const { n } = ring.use();
  const m: Map2 = { a: a[0], b: b[0], c: a[1], d: b[1] };
  const { zero, image, d, inverse, kills } = clock(m, n);
  const x = kills === undefined ? null : column(m, kills, n);
  const spots = Array.from({ length: n * n }, (_, i): P2 => [i % n, n - 1 - Math.floor(i / n)]);
  const grid = (on: Set<string>, label: string, mark?: string) => (
    <div>
      <div className="modulo" role="img" aria-label={label} style={{ "--n": n } as React.CSSProperties}>
        {spots.map((s) => (
          <i key={s.join()} data-on={on.has(s.join()) || undefined} data-mark={s.join() === mark || undefined} />
        ))}
      </div>
    </div>
  );
  return (
    <>
      <p>
        Your matrix has the columns <Triple v={a} /> and <Triple v={b} />, and the determinant {signed(area(a, b))}. Now calculate modulo <Scrub value={n} min={2} max={12} px={22} label="Modulo" on={(n) => ring.set({ n })} />.
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => [g.a, g.b].join() === [a, b].join())} on={(i) => own.set({ a: GIVEN[i].a, b: GIVEN[i].b })} label="Columns to begin with" />
      <div className="moduli">
        <div>
          <p className="lab">the columns that are sent to 0</p>
          {grid(zero, `${zero.size} of ${n * n} columns are sent to 0`, x?.join())}
        </div>
        <div>
          <p className="lab">the right sides that are reached</p>
          {grid(image, `${image.size} of ${n * n} right sides are reached`)}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
          <p className="big">
            Modulo {n} the determinant is {d}. {inverse !== undefined ? "It has an inverse." : "It has no inverse."}
          </p>
          {inverse !== undefined ? (
            <p>
              For {inverse} · {d} = 1. So only 0 is sent to 0, and all {n * n} right sides are reached.
            </p>
          ) : (
            <p>
              With <i>r</i> = {kills} we have <i>r</i> · {d} = 0. The column of the proof is <Triple v={x!} />, and it is sent to 0. In all {zero.size} columns are, and {image.size} right sides are reached: {zero.size} · {image.size} = {n * n}.
            </p>
          )}
          <p>The third line of the table never occurs here: there are only finitely many columns, so an injective map from them to themselves is surjective.</p>
        </div>
      </div>
    </>
  );
}

/** The reader's own matrix with two columns: which right sides whole numbers reach (`reach`), and what it does modulo n (`clock`). */
export default function OwnLattice({ show = "reach" }: { show?: "reach" | "clock" }) {
  return show === "reach" ? <Reached /> : <Clock />;
}
