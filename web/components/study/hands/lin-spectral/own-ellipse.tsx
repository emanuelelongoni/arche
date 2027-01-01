"use client";

import { useRef } from "react";
import { Choose, Grip, Scrub, kept } from "../kit";
import { dec } from "../numbers";
import { Within, say } from "../lin-det/parts";
import { level } from "../lin-forms/quadratic";
import { Arrow, CX, CY, Name, Sheet, Tip, to, type P2 } from "../lin-shared/sheet";
import { Whole } from "../lin-nearest/parts";
import { short as n } from "../lin-svd/short";
import { dot, send, unit } from "../lin-svd/plane";
import { axes, wide, type Sym } from "./plane2";
import "../lin-forms/own-form.css";

const GIVEN: { name: string; f: Sym }[] = [
  { name: "the example", f: { a: 5, b: 4, c: 5 } },
  { name: "tilted less", f: { a: 5, b: 2, c: 2 } },
  { name: "a circle", f: { a: 3, b: 0, c: 3 } },
  { name: "no ellipse", f: { a: 1, b: 2, c: 1 } },
];
const own = kept<{ f: Sym; at: number; v: P2; p: number }>({ f: GIVEN[0].f, at: 10, v: [3, 1], p: 1 });
const S = 62;
const POLY: { name: string; says: string; p: (x: number) => number }[] = [
  { name: "A", says: "*A*", p: (x) => x },
  { name: "A²", says: "*A*²", p: (x) => x * x },
  { name: "A − 1", says: "(*A* − 1)", p: (x) => x - 1 },
  { name: "A³ − 5A²", says: "(*A*³ − 5*A*²)", p: (x) => x ** 3 - 5 * x * x },
];

function Numbers() {
  const { f } = own.use();
  const one = (k: keyof Sym, name: string) => <Scrub value={k === "b" ? 2 * f.b : f[k]} min={k === "b" ? -8 : -2} max={k === "b" ? 8 : 5} step={k === "b" ? 2 : 1} px={16} label={name} on={(v) => own.set({ f: { ...f, [k]: k === "b" ? v / 2 : v } })} />;
  return (
    <>
      {one("a", "Coefficient of x squared")} <i>x</i>² + {one("b", "Coefficient of x y")} <i>xy</i> + {one("c", "Coefficient of y squared")} <i>y</i>²
    </>
  );
}
const Chosen = () => {
  const { f } = own.use();
  return <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.f.a === f.a && g.f.b === f.b && g.f.c === f.c)} on={(i) => own.set({ f: GIVEN[i].f })} label="A curve to begin with" />;
};

/** The reader's own curve ax² + 2bxy + cy² = 9: a unit vector that is turned (`turn`), or a vector split into its two shadows (`sum`). */
export default function OwnEllipse({ show = "turn" }: { show?: "turn" | "sum" }) {
  return show === "turn" ? <Turn /> : <Sum />;
}

function Turn() {
  const svg = useRef<SVGSVGElement>(null);
  const { f, at } = own.use();
  const { big, small, at: long, all } = axes(f);
  const turn = (t: number) => {
    const near = Math.round((t - long) / 90) * 90 + long;
    own.set({ at: !all && Math.abs(t - near) < 1.3 ? near : Math.round(t) });
  };
  const u = unit(at) as P2;
  const Au = send(wide(f), u) as P2;
  const value = dot(Au, u);
  const side = dot(Au, unit(at + 90));
  const good = Math.abs(side) < 1e-9;
  const way = value > 1e-9 ? 3 / Math.sqrt(value) : null;
  // Au is drawn at a third of its length, so that it stays on the sheet.
  const part = (v: P2): P2 => [v[0] / 3, v[1] / 3];
  return (
    <>
      <p>
        <Numbers /> = 9. Turn the unit vector <i>u</i>. Or begin with
      </p>
      <Chosen />
      <div className="duo">
        <Sheet svg={svg} s={S} label={`The curve, and a unit vector turned by ${dec(at, 0)} degrees`}>
          <Within>
            {level({ a: f.a, h: f.b, c: f.c }, 9, 6).map((p, i) => (
              <path key={i} className="level level-plus" d={`M${p.map((x) => to(x, S)).join("L")}`} />
            ))}
            <Whole d={u} s={S} />
            {way && way < 6 && <circle className="shadow-end" cx={CX + u[0] * way * S} cy={CY - u[1] * way * S} r={6} />}
          </Within>
          <Arrow v={part(Au)} s={S} kind="b" thin />
          <Arrow v={u} s={S} kind="a" />
          <Name v={u} s={S}>
            u
          </Name>
          <Grip svg={svg} x={CX + u[0] * S} y={CY - u[1] * S} now={Math.round(at)} kind="a" label="Turn the unit vector u" move={(x, y) => turn((Math.atan2(CY - y, x - CX) * 180) / Math.PI)} nudge={(d) => turn(Math.round(at) + d * 2)} />
        </Sheet>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
          <p>
            ⟨<i>Au</i>, <i>u</i>⟩ {way && value < 0.005 ? <>is positive, but smaller than 0.005</> : <>= {n(value)}</>}. {way ? <>In this direction the curve is {n(way)} away from the origin.</> : <>This is not positive, so in this direction there is no curve.</>}
          </p>
          <p className="big">{good ? (all ? "Every direction is an axis." : <>An axis: <i>Au</i> = {n(value)} <i>u</i>.</>) : say("*Au* points to another direction.")}</p>
          <p>
            {all
              ? say("*A* is a multiple of 1. There is no longest and no shortest way, or all are both.")
              : good
                ? `${Math.abs(value - big) < 1e-9 ? "No unit vector gives a larger value." : "No unit vector gives a smaller value."} The other axis is perpendicular to this one, with the value ${n(Math.abs(value - big) < 1e-9 ? small : big)}.`
                : say(`Its part perpendicular to *u* has the size ${n(Math.abs(side))}. So the value grows if you turn a little ${side > 0 ? "to the left" : "to the right"}. Can you find a place where it no longer grows?`)}
          </p>
          <p className="lab">{say("The thin arrow is one third of *Au*.")}</p>
        </div>
      </div>
    </>
  );
}

function Sum() {
  const svg = useRef<SVGSVGElement>(null);
  const { f, v, p } = own.use();
  const { big, small, at, all } = axes(f);
  const [e, g] = [unit(at), unit(at + 90)];
  const [x, y] = [dot(v, e), dot(v, g)];
  const [P, Q]: P2[] = [[x * e[0], x * e[1]], [y * g[0], y * g[1]]];
  const s = 46;
  const { says, p: poly } = POLY[p];
  const [k, l] = [poly(big), poly(small)];
  const out = [k * P[0] + l * Q[0], k * P[1] + l * Q[1]];
  return (
    <>
      <p>
        <i>A</i> belongs to your curve, <Numbers />. Pull <i>v</i>, and choose what to calculate:
      </p>
      <Choose names={POLY.map((q) => q.name)} at={p} on={(p) => own.set({ p })} label="A polynomial in A" />
      <div className="duo">
        <Sheet svg={svg} s={s} label={`The vector v = (${v.join(", ")}) and its shadows on the two axes`}>
          <Within>
            <Whole d={e as P2} s={s} />
            <Whole d={g as P2} s={s} />
            <path className="guide" d={`M${to(P, s)}L${to(v, s)}L${to(Q, s)}`} />
          </Within>
          <Arrow v={P} s={s} kind="a" />
          <Arrow v={Q} s={s} kind="b" />
          <Arrow v={v} s={s} kind="c" />
          <Name v={v} s={s}>
            v
          </Name>
          <Tip svg={svg} v={v} s={s} kind="a" name="The vector v" on={(v) => own.set({ v })} />
        </Sheet>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          {all ? (
            <>
              <p>{say(`Here there is one eigenvalue, ${n(big)}, and one projection, the identity.`)}</p>
              <p className="big">
                {say(says)}
                <i>v</i> = {n(k)} <i>v</i>
              </p>
            </>
          ) : (
            <>
              <p>{say(`The eigenvalues are ${n(big)} and ${n(small)}. The green arrow is *Pv*, the other one *Qv*.`)}</p>
              <p className="big">
                {say(says)}
                <i>v</i> = {n(k)} <i>Pv</i> {l < -1e-9 ? "−" : "+"} {n(Math.abs(l))} <i>Qv</i>
              </p>
              <p>{say(`This is about (${n(out[0])}, ${n(out[1])}). Whatever polynomial you choose, the shadows stay the same, and only the two numbers change.`)}</p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
