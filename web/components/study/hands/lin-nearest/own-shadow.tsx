"use client";

import { useRef } from "react";
import { Choose, Grip, kept, signed } from "../kit";
import { clamp } from "../numbers";
import { Within, say } from "../lin-det/parts";
import { QQ, q } from "../lin-shared/exact";
import { Ratio, Table } from "../lin-shared/parts";
import { Arrow, CX, CY, Name, Sheet, Tip, type P2 } from "../lin-shared/sheet";
import { Beside, Pair, Right, Whole } from "./parts";
import { along, apply, det, dot, minus, num, short, squared } from "./right";

/** The reader's own table (the line of w), stick, point on the table in half steps, and direction of the light. */
const own = kept<{ w: P2; v: P2; t: number; d: P2 }>({ w: [2, 1], v: [1, 3], t: 4, d: [1, -1] });
const S = 44;
const LIGHTS: { name: string; w: P2; d: P2 }[] = [
  { name: "the example", w: [1, 0], d: [1, -1] },
  { name: "at a right angle", w: [2, 1], d: [1, -2] },
  { name: "a tilted table", w: [2, 1], d: [0, -1] },
  { name: "along the table", w: [2, 1], d: [-2, -1] },
];

/** The nearest point of a line, sought by hand (`near`), and the shadow in a light that may be slanted (`slant`). */
export default function OwnShadow({ show = "near" }: { show?: "near" | "slant" }) {
  return show === "near" ? <Near /> : <Slant />;
}

function Near() {
  const svg = useRef<SVGSVGElement>(null);
  const { w, v, t } = own.use();
  const flat = !w[0] && !w[1];
  const e = short(w);
  const most = Math.floor(9 / Math.max(1, Math.abs(e[0]), Math.abs(e[1])));
  const half = flat ? 0 : clamp(t, -most, most);
  const u: P2 = [(e[0] * half) / 2, (e[1] * half) / 2];
  const k = flat ? q(0) : q(dot(v, e), dot(e, e));
  const test = q(2 * dot(v, e) - half * dot(e, e), 2);
  const high = flat ? q(dot(v, v)) : q(det(v, e) ** 2, dot(e, e));
  const off = QQ.mul(squared(minus(k, q(half, 2))), q(dot(e, e)));
  const put = (n: number) => n !== t && own.set({ t: clamp(n, -most, most) });
  return (
    <>
      <p>{say("The table is the line of *w*. Pull the point *u* along it. Can you bring it as near to *v* as possible? You may also move *v* and *w*.")}</p>
      <div className="duo">
        <Sheet svg={svg} s={S} label={`The point v = (${v.join(", ")}) and the line of (${e.join(", ")}). The point u is (${u.join(", ")})`}>
          <Within>{!flat && <Whole d={w} s={S} kind="own-line" />}</Within>
          <Arrow v={v} from={u} s={S} kind="b" thin />
          {test[0] === 0 && !flat && <Right at={u} d={e} e={[v[0] - u[0], v[1] - u[1]]} s={S} />}
          <Name v={v} s={S}>
            v
          </Name>
          {u.join() !== w.join() && (
            <Beside v={w} s={S}>
              w
            </Beside>
          )}
          <text className="cap" x={CX + u[0] * S + 10} y={CY - u[1] * S + 30}>
            u
          </text>
          <Tip svg={svg} v={w} s={S} kind="b" name="The direction w of the table" on={(w) => own.set({ w })} />
          <Tip svg={svg} v={v} s={S} kind="b" name="The end v of the stick" on={(v) => own.set({ v })} />
          {!flat && (
            <Grip
              svg={svg}
              x={CX + u[0] * S}
              y={CY - u[1] * S}
              now={u[0]}
              says={`${u[0]} and ${u[1]}`}
              kind="a"
              label="The point u of the table"
              move={(x, y) => put(Math.round((2 * dot([(x - CX) / S, (CY - y) / S], e)) / dot(e, e)))}
              nudge={(d) => put(half + d)}
            />
          )}
        </Sheet>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
          {flat ? (
            <p className="big">{say("With *w* = 0 the table is only the point 0. So 0 is the nearest point.")}</p>
          ) : (
            <>
              <p>
                {say("The product of *v* − *u* with the direction ")}({e.map(signed).join(", ")}) is <Ratio v={test} />.
              </p>
              <p className="big">{say(test[0] ? "It is not 0. So a nearer point exists." : "It is 0. No point of the table is nearer.")}</p>
              <p>
                {test[0] ? (
                  <>
                    {say("The sign says where to go: ")}
                    {test[0] > 0 ? "in this direction" : "against this direction"}. {k[1] <= 2 ? (
                      say("There is a place where the product is 0.")
                    ) : (
                      <>
                        {say("The nearest point *p* lies between two of your steps, at ")}
                        <Pair v={[QQ.mul(k, q(e[0])), QQ.mul(k, q(e[1]))]} />.
                      </>
                    )}
                  </>
                ) : (
                  say("You have compared *u* with all other points, by one multiplication.")
                )}
              </p>
              <p>
                With the nearest point <i>p</i>,{" "}
                {["‖*v* − *u*‖²", " = ", "‖*v* − *p*‖²", " + ", "‖*p* − *u*‖²", " = "].map((t, i) => (
                  <span key={i} style={i % 2 ? undefined : { whiteSpace: "nowrap" }}>
                    {say(t)}
                  </span>
                ))}
                <Ratio v={high} /> + <Ratio v={off} />
              </p>
            </>
          )}
        </div>
      </div>
    </>
  );
}

function Slant() {
  const svg = useRef<SVGSVGElement>(null);
  const { w, v, d } = own.use();
  const P = along(w, d);
  const Pv = P && apply(P, v);
  const at = Pv && (Pv.map(num) as P2);
  const right = dot(w, d) === 0;
  const lies = det(v, w) === 0;
  return (
    <>
      <p>{say("The table is the line of *w* again, and the light falls along *d*. Pull *w*, *d* and *v*, or begin with")}</p>
      <Choose names={LIGHTS.map((g) => g.name)} at={LIGHTS.findIndex((g) => [g.w, g.d].join() === [w, d].join())} on={(i) => own.set({ w: LIGHTS[i].w, d: LIGHTS[i].d })} label="A table and a light to begin with" />
      <div className="duo">
        <Sheet svg={svg} s={S} label={`The line of (${w.join(", ")}), and light along (${d.join(", ")})`}>
          <Within>
            {(w[0] || w[1]) && <Whole d={w} s={S} kind="own-line" />}
            {(d[0] || d[1]) && <Whole d={d} at={v} s={S} />}
          </Within>
          {at && <Arrow v={at} from={v} s={S} kind="b" thin />}
          {at && right && <Right at={at} d={w} e={[v[0] - at[0], v[1] - at[1]]} s={S} />}
          <Arrow v={d} s={S} kind="b" />
          <Name v={d} s={S}>
            d
          </Name>
          <Beside v={w} s={S}>
            w
          </Beside>
          <Name v={v} s={S}>
            v
          </Name>
          {at && <circle className="shadow-end" cx={CX + at[0] * S} cy={CY - at[1] * S} r={7} />}
          <Tip svg={svg} v={d} s={S} kind="b" name="The direction d of the light" on={(d) => own.set({ d })} />
          <Tip svg={svg} v={w} s={S} kind="a" name="The direction w of the table" on={(w) => own.set({ w })} />
          <Tip svg={svg} v={v} s={S} kind="b" name="The end v of the stick" on={(v) => own.set({ v })} />
        </Sheet>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
          {!P || !Pv ? (
            <>
              <p className="big">There is no shadow.</p>
              <p>{say(!w[0] && !w[1] ? "With *w* = 0 there is no line on which it could fall." : !d[0] && !d[1] ? "With *d* = 0 the light has no direction." : "The light runs along the table and never meets it, except from points of the table itself.")}</p>
            </>
          ) : (
            <>
              <p>
                <i>P</i> = <Table of={P.map((r) => r.map((x, i) => <Ratio key={i} v={x} />))} /> &ensp; <i>P</i>
                <i>v</i> = <Pair v={Pv} />
              </p>
              <p className="big">{say(right ? "Both equations hold." : "*P*² = *P* holds, and the second equation fails.")}</p>
              <p>
                {right
                  ? say("⟨*Px*, *y*⟩ = ⟨*x*, *Py*⟩ for all *x* and *y*, because the table of *P* is symmetric. The light falls at a right angle, and *Pv* is the nearest point.")
                  : say(`⟨*Px*, *y*⟩ = ⟨*x*, *Py*⟩ would need a symmetric table. ${lies ? "This *v* lies on the line and stays where it is, but for every point off the line there is a nearer one than its shadow." : "The point of the line that is nearest to *v* is another one."}`)}
              </p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
