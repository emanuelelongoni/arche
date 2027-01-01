"use client";

import { at, fold, inverse } from "../fld-shared/cube";
import { poly, power, sum } from "../fld-shared/four";
import { Choose, Scrub, kept } from "../kit";
import { dec } from "../numbers";
import { raised } from "../fld-shared/raised";
import "../fld-shared/tables.css";

/** The coefficients of the reader's own polynomial, the constant one first. */
const own = kept<{ f: number[] }>({ f: [1, -3, 0, -1, 1, 0] });
const GIVEN = [
  { name: "a² + a = 3", f: [-3, 1, 1, 0, 0, 0] },
  { name: "a⁵ = 2a²", f: [0, 0, -2, 0, 0, 1] },
  { name: "a⁴ − 3a = a³ − 1", f: [1, -3, 0, -1, 1, 0] },
  { name: "(a³ − 2)(a² − a)", f: [0, 2, -2, 0, -1, 1] },
];
const [W, H] = [520, 380];
const NAMES = ["c", "ωc", "ω²c"];

/** The reader's own equation f(a) = 0: is it true for the three cube roots of 2 (`true`), and what does f(a) become when the powers fold back (`fold`)? */
export default function OwnEquation({ show = "true" }: { show?: "true" | "fold" }) {
  const { f } = own.use();
  const r = fold(f);
  const none = r.every((n) => !n);
  const points = [0, 1, 2].map((k) => at(r, k));
  const wide = Math.max(1, ...points.flatMap(([x, y]) => [Math.abs(x) / 1.35, Math.abs(y)]));
  const P = ([x, y]: number[]) => [W / 2 + (x / wide) * 150, H / 2 - (y / wide) * 150];
  const inv = none ? null : inverse(r);
  const folded = f.flatMap((c, i) => (i > 2 && c ? [`${power("a", i)} = ${i === 3 ? "2" : i === 4 ? "2a" : "2a²"}`] : []));
  const inA = (t: number[]) => sum(t, ["", "a", "a²"]);
  return (
    <>
      <p>
        {show === "true" ? "Your equation:" : "Your polynomial is still here:"}{" "}
        <span className="four">
          {f.map((_, k) => {
            const i = 5 - k;
            const n = f[i];
            return (
              <span key={i}>
                {k > 0 ? (n < 0 ? " − " : " + ") : ""}
                <Scrub value={n} min={-9} max={9} label={i ? `Coefficient of a to the ${i}` : "Constant coefficient"} show={(v) => (k ? Math.abs(v) : `${v < 0 ? "−" : ""}${Math.abs(v)}`)} on={(v) => own.set({ f: f.map((o, j) => (j === i ? v : o)) })} />
                <i>{raised(power("a", i))}</i>
              </span>
            );
          })}
        </span>
        {show === "true" && " = 0"}
      </p>
      <Choose names={GIVEN.map((g) => raised(g.name))} at={GIVEN.findIndex((g) => g.f.join() === f.join())} on={(i) => own.set({ f: GIVEN[i].f })} label="An equation to begin with" />
      {show === "true" ? (
        <div className="duo">
          <svg viewBox={`0 0 ${W} ${H}`} className="art art--square" role="img" aria-label="The values of the left side at the three cube roots of 2, in the complex plane">
            <path className="axis" d={`M20 ${H / 2}H${W - 20}M${W / 2} 16V${H - 16}`} />
            {none ? (
              <>
                <circle cx={W / 2} cy={H / 2} r={11} className="dot-a" />
                <text data-start x={W / 2 + 20} y={H / 2 - 18} className="sym">
                  all three at 0
                </text>
              </>
            ) : (
              points.map((p, k) => {
                const [x, y] = P(p);
                const twin = points.findIndex((q) => Math.hypot(q[0] - p[0], q[1] - p[1]) < 1e-9);
                return (
                  <g key={k}>
                    <circle cx={x.toFixed(1)} cy={y.toFixed(1)} r={9} className={k ? "dot-b" : "dot-a"} />
                    {twin === k && (
                      <text x={x.toFixed(1)} y={(y > H / 2 + 2 ? y + 32 : y - 20).toFixed(1)} className="sym">
                        {points.every((q) => Math.hypot(q[0] - p[0], q[1] - p[1]) < 1e-9) ? "all three" : `at ${NAMES[k]}`}
                      </text>
                    )}
                  </g>
                );
              })
            )}
            {!none && (
              <text x={W / 2 - 14} y={H / 2 + 24}>
                0
              </text>
            )}
          </svg>
          <div className="duo__say" aria-live="polite" style={{ "--say": "12em" } as React.CSSProperties}>
            <p className="big">{none ? "True for all three." : "False for all three."}</p>
            <p>
              {f.every((n) => !n)
                ? "Your polynomial is 0. This is a multiple of X³ − 2 too, but it says nothing about a."
                : none
                  ? "Your polynomial is a multiple of X³ − 2. The dots show the value of the left side at c, ωc and ω²c. All of them lie at 0."
                  : `The dots show the value of the left side at each of the three roots. None lies at 0. Divided by X³ − 2 your polynomial leaves the remainder ${poly(r)}, and this has too small a degree to vanish at any of them.`}
            </p>
            {!none && points.every((p) => Math.hypot(...p) > 0) && Math.min(...points.map((p) => Math.hypot(...p))) < wide / 25 && <p>One of them comes close: its distance from 0 is about {dec(Math.min(...points.map((p) => Math.hypot(...p))), 3)}.</p>}
          </div>
        </div>
      ) : (
        <div className="duo__say" aria-live="polite" style={{ "--say": "9.5em" } as React.CSSProperties}>
          <p className="big">
            Its value is {inA(r)}
            {none ? "." : ", and this has an inverse."}
          </p>
          <p>{folded.length ? raised(`The high powers have folded back: ${folded.join(", ")}.`) : "There was nothing to fold back: only 1, a and a² occur."}</p>
          <p>{inv ? `1 / (${inA(r)}) = ${inv.under === 1 ? inA(inv.top) : `(${inA(inv.top)}) / ${inv.under}`}, for each of the three roots.` : "It is 0, the only element of ℚ[a] without an inverse. Change one coefficient, and there is one again."}</p>
        </div>
      )}
    </>
  );
}
