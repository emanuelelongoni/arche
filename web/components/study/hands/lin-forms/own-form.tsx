"use client";

import { useRef } from "react";
import { Choose, Scrub, kept, signed } from "../kit";
import { Within, say } from "../lin-det/parts";
import { Triple } from "../lin-shared/parts";
import { Arrow, Name, Sheet, Tip, to, type P2 } from "../lin-shared/sheet";
import { across, disc, level, signs, square, type Form } from "./quadratic";
import "./own-form.css";

const GIVEN: { name: string; f: Form }[] = [
  { name: "the example", f: { a: 1, h: 3, c: 1 } },
  { name: "only mixed terms", f: { a: 0, h: 1, c: 0 } },
  { name: "only plus", f: { a: 2, h: 1, c: 2 } },
  { name: "one square", f: { a: 1, h: 1, c: 1 } },
];
/** The reader's own form in two variables, and the vector with which they begin. */
const own = kept<{ f: Form; e: P2 }>({ f: GIVEN[0].f, e: [1, 1] });
const S = 46;
const L = 4;
const par = (n: number) => (n < 0 ? `(${signed(n)})` : `${n}`);
/** ax² + 2hxy + cy², as one writes it. */
export function written({ a, h, c }: Form, x = "x", y = "y") {
  const t = [[a, `*${x}*²`], [2 * h, `*${x}**${y}*`], [c, `*${y}*²`]] as [number, string][];
  const some = t.filter(([n]) => n);
  return some.length ? some.map(([n, v], i) => `${i ? (n < 0 ? " − " : " + ") : n < 0 ? "−" : ""}${Math.abs(n) === 1 ? "" : Math.abs(n)}${v}`).join("") : "0";
}
const COUNT = ["no", "one", "two"];

/** A form of the reader's own, made diagonal from a vector of their choice: the coefficients (`begin`), or their signs (`signs`). */
export default function OwnForm({ show = "begin" }: { show?: "begin" | "signs" }) {
  const svg = useRef<SVGSVGElement>(null);
  const { f, e } = own.use();
  const [qe, d] = [square(f, e), disc(f)];
  const g = qe ? across(f, e)! : null;
  const qg = g ? square(f, g) : 0;
  const k = g ? e[0] * g[1] - e[1] * g[0] : 0;
  const { plus, minus } = signs(f);
  const zero = !f.a && !f.h && !f.c;
  const entry = (at: keyof Form, name: string) => <Scrub value={at === "h" ? 2 * f.h : f[at]} min={at === "h" ? -8 : -4} max={at === "h" ? 8 : 4} step={at === "h" ? 2 : 1} px={16} label={name} on={(n) => own.set({ f: { ...f, [at]: at === "h" ? n / 2 : n } })} />;
  const curves = (l: number) => level(f, l, 7).map((p, i) => <path key={i} className={l > 0 ? "level level-plus" : "level level-minus"} d={`M${p.map((x) => to(x, S)).join("L")}`} />);
  const sum = `*q*(*s* *e* + *t* *f*) = ${written({ a: qe, h: 0, c: qg }, "s", "t")}`;
  return (
    <>
      <p>
        <i>q</i> = {entry("a", "Coefficient of x squared")} <i>x</i>² + {entry("h", "Coefficient of x y")} <i>xy</i> + {entry("c", "Coefficient of y squared")} <i>y</i>². Pull <i>e</i>, the vector with which you begin. Or take
      </p>
      <Choose names={GIVEN.map((x) => x.name)} at={GIVEN.findIndex((x) => x.f.a === f.a && x.f.h === f.h && x.f.c === f.c)} on={(i) => own.set({ f: GIVEN[i].f })} label="A form to begin with" />
      <div className="duo">
        <Sheet svg={svg} s={S} label={`The form with the coefficients ${f.a}, ${2 * f.h}, ${f.c}. The vector e has the value ${qe}`}>
          <Within>
            {curves(L)}
            {curves(-L)}
            {g && <path className="guide" d={`M${to([-9 * g[0], -9 * g[1]], S)}L${to([9 * g[0], 9 * g[1]], S)}`} />}
          </Within>
          <Arrow v={e} s={S} kind="a" />
          {g && Math.max(...g.map(Math.abs)) < 5 && (
            <>
              <Arrow v={g} s={S} kind="c" />
              <Name v={g} s={S}>
                f
              </Name>
            </>
          )}
          <Name v={e} s={S}>
            e
          </Name>
          <Tip svg={svg} v={e} s={S} kind="a" name="The vector e" on={(e) => own.set({ e })} />
        </Sheet>
        <div className="duo__say" aria-live="polite" style={{ "--say": "16em" } as React.CSSProperties}>
          {zero ? (
            <>
              <p className="big">The zero form has no good vector.</p>
              <p>It is diagonal in every basis, with zeros alone.</p>
            </>
          ) : !g ? (
            <>
              <p className="big">{say("*q*(*e*) = 0. So this step cannot begin with *e*.")}</p>
              <p>{e.some(Boolean) ? say("It would divide by *q*(*e*). Take another vector.") : "The vector 0 is never a beginning."}</p>
            </>
          ) : show === "begin" ? (
            <>
              <p>
                {say(`*q*(*e*) = ${signed(qe)}. Perpendicular to *e* for this form is`)} <i>f</i> = <Triple v={g} />, {say(`with *q*(*f*) = ${signed(qg)}. So`)}
              </p>
              <p className="big">{say(`${sum}.`)}</p>
              <p>
                {qg
                  ? say(`The product of the coefficients is ${signed(qe * qg)} = ${par(d)} · ${Math.abs(k)}². Here ${signed(d)} is the determinant of the matrix of *q*. Another beginning can change only the factor that is a square.`)
                  : say(`One coefficient is 0, and it will be so with every beginning: the determinant of the matrix of *q* is 0.`)}
              </p>
            </>
          ) : (
            <>
              <p>{say(`${sum}.`)}</p>
              <p className="big">
                {plus ? `${COUNT[plus][0].toUpperCase()}${COUNT[plus].slice(1)} plus` : "No plus"}, and {COUNT[minus]} minus.
              </p>
              <p>
                {say(
                  plus === 2
                    ? "Pull *e* wherever you like. *q* is positive on the whole plane, except in 0, so there is never a minus."
                    : plus === 1 && minus
                      ? "Pull *e* wherever you like: the coefficients change, but there is always one plus and one minus. *q* is positive on some lines, but not on the whole plane."
                      : plus
                        ? "Pull *e* wherever you like. *q* is positive on some lines, and never negative. The other coefficient is 0."
                        : `*q* is positive on no line. So no way leads to a plus${minus === 1 ? ", and the other coefficient is 0" : ""}.`,
                )}
              </p>
            </>
          )}
          <p className="lab">
            <span className="key key-plus" /> <i>q</i> = {L} &ensp; <span className="key key-minus" /> <i>q</i> = −{L}
          </p>
        </div>
      </div>
    </>
  );
}
