"use client";

import { useRef, useState } from "react";
import { Choose, Grip, kept } from "../kit";
import { clamp, dec } from "../numbers";
import { Within, say } from "../lin-det/parts";
import { Whole } from "../lin-nearest/parts";
import { Arrow, CX, CY, Name, Sheet, to, type P2 } from "../lin-shared/sheet";
import { longest, send, singular, unit, type Map2 } from "./plane";
import { short as n } from "./short";
import { apart, between, polar } from "./table";
import "./own-map.css";
import "./own-polar.css";

const GIVEN: { name: string; m: Map2 }[] = [
  { name: "the shear", m: { a: 1, b: 1, c: 0, d: 1 } },
  { name: "a strong turn", m: { a: 0.5, b: -1.5, c: 1, d: 0.5 } },
  { name: "with a reflection", m: { a: 1.5, b: 0.5, c: 1, d: -1 } },
  { name: "pressed flat", m: { a: 1, b: 2, c: 0.5, d: 1 } },
];
const KEYS = ["a", "b", "c", "d"] as const;
const own = kept({ m: GIVEN[0].m, at: 0 });
const S = 72;
// Is x more than its two decimals show?
const cut = (x: number, places = 2) => Math.abs(x * 10 ** places - Math.round(x * 10 ** places)) > 1e-6;
const about = (m: Map2) => (KEYS.some((k) => cut(m[k])) ? "≈" : "=");
const Four = ({ m }: { m: Map2 }) => (
  <span className="mat">
    {KEYS.map((k) => (
      <span key={k}>{n(m[k])}</span>
    ))}
  </span>
);
const Chosen = () => {
  const { m } = own.use();
  return <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => KEYS.every((k) => g.m[k] === m[k]))} on={(i) => own.set({ m: GIVEN[i].m })} label="A map to begin with" />;
};
const side = (d: number) => `${cut(d) ? "about " : ""}${n(Math.abs(d))}°${Math.abs(d) < 0.005 || Math.abs(d) > 179.99 ? "" : d > 0 ? " to the left" : " to the right"}`;

/** The reader's own map as a stretch and then a map that keeps lengths (`steps`), and the nearest map that keeps lengths (`near`). */
export default function OwnPolar({ show = "steps" }: { show?: "steps" | "near" }) {
  return show === "steps" ? <Steps /> : <Near />;
}

function Steps() {
  const svg = useRef<SVGSVGElement>(null);
  const [step, setStep] = useState(0);
  const { m, at } = own.use();
  const { P, U, exact } = polar(m);
  const reflects = m.a * m.d - m.b * m.c < -1e-9;
  const none = KEYS.every((k) => !m[k]);
  const x = unit(at) as P2;
  const go = (v: P2, k: number) => (k > 1 ? send(U, send(P, v)) : k ? send(P, v) : v) as P2;
  const long = longest(m);
  const [e, f] = [unit(long) as P2, unit(long + 90) as P2];
  const box = (k: number) => `M${[[1, 1], [-1, 1], [-1, -1], [1, -1]].map(([s, t]) => to(go([(s * e[0] + t * f[0]) * 0.8, (s * e[1] + t * f[1]) * 0.8], k), S)).join("L")}Z`;
  const [Px, Ax] = [go(x, 1), go(x, 2)];
  const flat = Math.hypot(...Px) < 1e-9;
  const [one, two] = flat ? [0, 0] : [between(x, Px), between(Px, Ax)];
  const near = Math.round((at - long) / 90) * 90 + long;
  const turn = (t: number) => {
    const k = Math.round((t - long) / 90) * 90 + long;
    own.set({ at: Math.abs(t - k) < 1.3 ? k : Math.round(t) });
  };
  const axis = !none && Math.abs(at - near) < 1e-9 && singular(m)[0] - singular(m)[1] > 1e-9;
  const corner = (p: "a" | "b", q: "c" | "d") => {
    const set = (u: number, v: number) => {
      const next = { ...m, [p]: clamp(Math.round(u * 2) / 2, -2, 2), [q]: clamp(Math.round(v * 2) / 2, -2, 2) };
      if (KEYS.some((k) => next[k] !== m[k])) own.set({ m: next });
    };
    return { x: CX + m[p] * S, y: CY - m[q] * S, now: m[p], min: -2, max: 2, says: `${m[p]} and ${m[q]}`, move: (px: number, py: number) => set((px - CX) / S, (CY - py) / S), nudge: (d: number, up: boolean) => (up ? set(m[p], m[q] + d / 2) : set(m[p] + d / 2, m[q])) };
  };
  return (
    <>
      <p>{say(step === 2 ? "After both steps you may also pull the images of (1, 0) and (0, 1), and so change the map. Or take" : "Go through the two steps. Before the first one you may turn the vector *x*. Or take")}</p>
      <div>
        <Chosen />
      </div>
      <Choose names={["before", "after P", "after P and U"]} at={step} on={setStep} label="The steps" />
      <div className="duo">
        <Sheet svg={svg} s={S} label={["A square on the axes", "The square is stretched to a rectangle", "The rectangle is carried on"][step]}>
          <Within>
            <Whole d={e} s={S} />
            <Whole d={f} s={S} />
            {step > 0 && <path className="stage stage--old" d={box(step - 1)} />}
            <path className="stage" d={box(step)} />
          </Within>
          {step > 0 && <Arrow v={go(x, step - 1)} s={S} kind="c" thin />}
          <Arrow v={go(x, step)} s={S} kind="a" />
          <Name v={go(x, step)} s={S}>
            {["x", "Px", "Ax"][step]}
          </Name>
          {step === 0 && <Grip svg={svg} x={CX + x[0] * S} y={CY - x[1] * S} now={Math.round(at)} kind="a" label="Turn the vector x" move={(px, py) => turn((Math.atan2(CY - py, px - CX) * 180) / Math.PI)} nudge={(d) => turn(Math.round(at) + d * 2)} />}
          {step === 2 && (
            <>
              <Grip svg={svg} {...corner("a", "c")} kind="b" label="The image of (1, 0)" />
              <Grip svg={svg} {...corner("b", "d")} kind="b" label="The image of (0, 1)" />
            </>
          )}
        </Sheet>
        <div className="duo__say" aria-live="polite" style={{ "--say": "16em" } as React.CSSProperties}>
          <p>
            <i>A</i> = <Four m={m} /> &ensp; <i>P</i> {about(P)} <Four m={P} />
          </p>
          <p>{!exact && "One possible choice: "}<i>U</i> {about(U)} <Four m={U} /></p>
          {none ? (
            <p className="big">Everything is pressed to 0. Every U would do.</p>
          ) : (
            <>
              <p className="big">{reflects ? say("*U* is a reflection.") : exact ? say(`*U* turns by ${side(between([1, 0], [U.a, U.c]))}.`) : say("*U* is not determined.")}</p>
              <p>
                {flat ? (
                  say("Your *x* is pressed to 0, and one cannot see where *U* sends its direction.")
                ) : axis ? (
                  say(`Your *x* lies on an axis. *P* does not turn it, so the whole change of direction${reflects ? "" : `, ${side(two)},`} comes from *U*.`)
                ) : (
                  say(`*P* turns your *x* by ${side(one)}, and then *U* ${reflects ? "carries it on" : "turns it"} by ${side(two)}. From *x* to *Ax* it is ${side(between(x, Ax))}.`)
                )}
              </p>
            </>
          )}
        </div>
      </div>
    </>
  );
}

function Near() {
  const svg = useRef<SVGSVGElement>(null);
  const { m } = own.use();
  const [at, setAt] = useState(0);
  const [mirror, setMirror] = useState(0);
  const { U, exact } = polar(m);
  const reflects = m.a * m.d - m.b * m.c < -1e-9;
  const s = mirror ? -1 : 1;
  // The best angle among the turns, or among the reflections.
  const best = (Math.atan2(m.c - s * m.b, m.a + s * m.d) * 180) / Math.PI;
  // In this kind all maps are equally near.
  const same = Math.hypot(m.c - s * m.b, m.a + s * m.d) < 1e-9;
  const near = (t: number) => Math.abs(((t - best + 540) % 360) - 180) < 1.3;
  // The cross lies exactly at the best place as soon as it comes close, also if A is what moves.
  const lies = !same && near(at) ? best : at;
  const right = same || lies === best;
  const [c, d] = unit(lies);
  const Q = { a: c, b: -s * d, c: d, d: s * c };
  const [s1, s2] = singular(m);
  const [now, least] = [apart(m, Q), (s1 - 1) ** 2 + (s2 - 1) ** 2];
  const done = right && (!exact || (mirror === 1) === reflects);
  const turn = (t: number) => setAt(!same && near(t) ? best : Math.round(t));
  const [p, q]: P2[] = [[m.a, m.c], [m.b, m.d]];
  return (
    <>
      <p>{say("The thick arrows are the columns of your *A*. Lay the cross *Q* as near to them as you can: turn it, or take a reflected one.")}</p>
      <Choose names={["a turned cross", "a reflected cross"]} at={mirror} on={setMirror} label="The kind of Q" />
      <div className="duo">
        <Sheet svg={svg} s={S} label={`The columns of A, and a cross turned by ${dec(lies, 0)} degrees`}>
          <path className="goal" strokeDasharray="4 5" d={`M${to([Q.a, Q.c], S)}L${to(p, S)}M${to([Q.b, Q.d], S)}L${to(q, S)}`} />
          <Arrow v={p} s={S} kind="a" />
          <Arrow v={q} s={S} kind="b" />
          <Arrow v={[Q.a, Q.c]} s={S} kind="a" thin />
          <Arrow v={[Q.b, Q.d]} s={S} kind="b" thin />
          <Grip svg={svg} x={CX + Q.a * S} y={CY - Q.c * S} now={Math.round(lies)} kind="a" label="Turn the cross Q" move={(x, y) => turn((Math.atan2(CY - y, x - CX) * 180) / Math.PI)} nudge={(d) => turn(Math.round(lies) + d * 2)} />
        </Sheet>
        <div className="duo__say" aria-live="polite" style={{ "--say": "12em" } as React.CSSProperties}>
          <p className="big">
            In squares the four differences add up to {cut(now, 3) && "about "}{n(now, 3)}
            {done ? ", and nothing is nearer." : "."}
          </p>
          <p>
            {done
              ? exact
                ? say("Your *Q* is the factor *U* of the polar decomposition, and the only nearest one.")
                : say("*A* has no inverse. So there are other maps that are just as near, among them one of the other kind.")
              : right
                ? say(`${same ? `All ${mirror ? "reflections" : "turns"} are equally near.` : `Among the ${mirror ? "reflections" : "turns"} this is the best one.`} But ${mirror ? "a turn" : "a reflection"} comes nearer, because the determinant of *A* is ${reflects ? "negative" : "positive"}.`)
                : `The least possible is (σ₁ − 1)² + (σ₂ − 1)² ${cut(least, 3) ? "≈" : "="} ${n(least, 3)}.`}
          </p>
          {done && <p><i>Q</i> {about(Q)} <Four m={Q} /></p>}
        </div>
      </div>
    </>
  );
}
