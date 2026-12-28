"use client";

import { useRef } from "react";
import { Choose, Scrub, kept, signed } from "../kit";
import { Within, say } from "../lin-det/parts";
import { Whole } from "../lin-nearest/parts";
import { Ratio, Table, Triple } from "../lin-shared/parts";
import { Arrow, Name, Sheet, Tip, type P2 } from "../lin-shared/sheet";
import { inBasis } from "./tables";

const GIVEN: { name: string; f: P2; w: P2 }[] = [
  { name: "w to 4w", f: [1, 2], w: [2, 1] },
  { name: "a projection", f: [2, -1], w: [1, 1] },
  { name: "back to 0", f: [1, -1], w: [2, 2] },
  { name: "f = 0", f: [0, 0], w: [1, 2] },
];
const own = kept<{ f: P2; w: P2; v: P2; b: [P2, P2] }>({ f: GIVEN[0].f, w: GIVEN[0].w, v: [1, -1], b: [[1, 1], [-1, 2]] });
const S = 30;
const Row = ({ f }: { f: P2 }) => (
  <>
    {([0, 1] as const).map((i) => (
      <span key={i}>
        {i > 0 && " + "}
        <Scrub value={f[i]} min={-3} max={3} px={18} label={`Coefficient of ${"xy"[i]} in f`} on={(n) => own.set({ f: i ? [f[0], n] : [n, f[1]] })} /> <i>{"xy"[i]}</i>
      </span>
    ))}
  </>
);
const Chosen = () => {
  const { f, w } = own.use();
  return <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.f.join() === f.join() && g.w.join() === w.join())} on={(i) => own.set({ f: GIVEN[i].f, w: GIVEN[i].w })} label="A functional and a vector to begin with" />;
};

/** The map v ↦ f(v)w with the reader's own f and w: what goes in and comes out (`measure`), or its trace in a basis of their own (`back`). */
export default function OwnThrough({ show = "measure" }: { show?: "measure" | "back" }) {
  return show === "back" ? <Back /> : <Measure />;
}

function Measure() {
  const svg = useRef<SVGSVGElement>(null);
  const { f, w, v } = own.use();
  const n = f[0] * v[0] + f[1] * v[1] || 0;
  const out: P2 = [n * w[0] || 0, n * w[1] || 0];
  const none = !(f[0] || f[1]) || !(w[0] || w[1]);
  const inside = Math.abs(out[0]) < 7.5 && Math.abs(out[1]) < 6.5;
  return (
    <>
      <p>
        <i>f</i>(<i>x</i>, <i>y</i>) = <Row f={f} />. Pull <i>w</i>, and the vector <i>v</i> that goes in. Or take
      </p>
      <Chosen />
      <div className="duo">
        <Sheet svg={svg} s={S} label={`v = (${v.join(", ")}) goes in, and (${out.join(", ")}) comes out`}>
          <Within>
            {(f[0] || f[1]) !== 0 && <Whole d={[-f[1], f[0]]} s={S} kind="perp-line" />}
            {(w[0] || w[1]) !== 0 && <Whole d={w} s={S} kind="own-line" />}
            <Arrow v={out} s={S} kind="a" thin />
          </Within>
          <Arrow v={v} s={S} kind="b" />
          <Arrow v={w} s={S} kind="a" />
          <Name v={w} s={S}>
            w
          </Name>
          <Name v={v} s={S}>
            v
          </Name>
          {inside && n !== 1 && !none && n !== 0 && (
            <Name v={out} s={S}>
              Tv
            </Name>
          )}
          <Tip svg={svg} v={w} s={S} kind="a" name="The vector w" most={3} on={(w) => own.set({ w })} />
          <Tip svg={svg} v={v} s={S} kind="b" name="The vector v" on={(v) => own.set({ v })} />
        </Sheet>
        <div className="duo__say" aria-live="polite" style={{ "--say": "14em" } as React.CSSProperties}>
          <p className="big">{say(`Only the number ${signed(n)} gets through.`)}</p>
          <p>
            {say("*Tv* = ")}
            {signed(n)} · <Triple v={w} /> = <Triple v={out} />. The matrix of <i>T</i> is <Table of={w.map((a) => f.map((b) => signed(a * b || 0)))} />, the column <Triple v={w} /> times the row <Triple v={f} />.
          </p>
          <p>
            {none
              ? say("*f* or *w* is 0, and everything goes to 0. This is the tensor 0.")
              : say("Whatever you put in, the result lies on the green line. What lies on the dashed line is measured as 0 and disappears.")}
          </p>
        </div>
      </div>
    </>
  );
}

function Back() {
  const svg = useRef<SVGSVGElement>(null);
  const { f, w, b } = own.use();
  const T = w.map((a) => f.map((c) => a * c || 0));
  const M = inBasis(T, b);
  const t = f[0] * w[0] + f[1] * w[1] || 0;
  return (
    <>
      <p>
        <i>f</i>(<i>x</i>, <i>y</i>) = <Row f={f} />, and <i>w</i> = (
        {([0, 1] as const).map((i) => (
          <span key={i}>
            {i > 0 && ", "}
            <Scrub value={w[i]} min={-3} max={3} px={18} label={`Coordinate ${i + 1} of w`} on={(n) => own.set({ w: i ? [w[0], n] : [n, w[1]] })} />
          </span>
        ))}
        ). Pull a basis as ugly as you like. Or take
      </p>
      <Chosen />
      <div className="duo">
        <Sheet svg={svg} s={46} net={M ? b : null} label={`The basis (${b[0].join(", ")}), (${b[1].join(", ")})`}>
          {b.map((v, i) => (
            <Arrow key={i} v={v} s={46} kind={i ? "b" : "a"} />
          ))}
          {b.map((v, i) => (
            <Name key={i} v={v} s={46}>
              b{"₁₂"[i]}
            </Name>
          ))}
          <Tip svg={svg} v={b[1]} s={46} kind="b" name="The second vector of the basis" on={(v) => own.set({ b: [b[0], v] })} />
          <Tip svg={svg} v={b[0]} s={46} kind="a" name="The first vector of the basis" on={(v) => own.set({ b: [v, b[1]] })} />
        </Sheet>
        <div className="duo__say" aria-live="polite" style={{ "--say": "14em" } as React.CSSProperties}>
          {M ? (
            <>
              <p>
                In your basis the matrix is <Table of={M.map((r) => r.map((v, j) => <Ratio key={j} v={v} />))} />.
              </p>
              <p className="big">
                <Ratio v={M[0][0]} /> {M[1][1][0] < 0 ? "−" : "+"} <Ratio v={[Math.abs(M[1][1][0]), M[1][1][1]]} /> = {signed(t)}
              </p>
            </>
          ) : (
            <p className="big">These two vectors are no basis.</p>
          )}
          <p>
            {say(`Without a basis: *f*(*w*) = ${signed(t)}. `)}
            {t === 1
              ? say("So *T* leaves *w* fixed, and *T*² = *T*. The trace counts the dimension of the image, a line.")
              : t === 0
                ? say(`${f.some((x) => x) && w.some((x) => x) ? "*T* sends *w* to 0, so *T*² = 0, although *T* is not 0." : "Here *T* = 0."}`)
                : say(`*T* sends *w* to ${t === -1 ? "−" : signed(t)}*w*, so *T*² = ${t === -1 ? "−" : signed(t)}*T*. The trace is the only eigenvalue besides 0.`)}
          </p>
        </div>
      </div>
    </>
  );
}
