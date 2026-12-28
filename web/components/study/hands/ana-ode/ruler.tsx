"use client";

import { useRef } from "react";
import { Grip, Scrub, kept } from "../kit";
import { clamp, dec } from "../numbers";
import { Axes, Board, plane } from "../ana-plane/parts";
import { apply, exp, num, times, type Pair } from "../ana-plane/two";
import { MACHINE, border, future, longest, nearly, ruler } from "./laws";

/** The reader's own machine x′ = −x + cy, y′ = −gy, where it begins, and a start for the law that is only nearly linear. */
const own = kept({ c: 10, g: 1, from: [0, 1] as Pair, t: 1, near: [0, 0.4] as Pair });
const long = ([x, y]: Pair) => Math.hypot(x, y);

function Machine({ c, g }: { c: number; g: number }) {
  return (
    <>
      <i>y</i> feeds <i>x</i> with the factor <Scrub value={c} min={0} max={12} label="How much y feeds x" on={(v) => own.set({ c: v })} />. By itself <i>y</i> changes as y′ = −gy, with g = <Scrub value={g} min={-0.5} max={3} step={0.5} px={18} label="The rate g in y′ = −gy" show={(v) => num(v, 1)} on={(v) => own.set({ g: v })} />.
    </>
  );
}

/** The solution, the circle and the ellipse through its start (`linear`), or the same machine with a small term x² (`nearly`). */
export default function Ruler({ show = "linear" }: { show?: "linear" | "nearly" }) {
  const { c, g, from, t, near } = own.use();
  return show === "nearly" ? <Nearly c={c} g={g} from={near} /> : <Linear c={c} g={g} from={from} t={t} />;
}

function Linear({ c, g, from, t }: { c: number; g: number; from: Pair; t: number }) {
  const box = useRef<SVGSVGElement>(null);
  const at = (s: number) => apply(exp(times(s, MACHINE(c, g))), from);
  const path = Array.from({ length: 401 }, (_, i) => at(i / 40));
  const now = at(t);
  const V = future(c, g);
  const has = g > 0;
  const v0 = ruler(V, from);
  // The ellipse: the point in each direction, made as long as the ruler asks.
  const oval = Array.from({ length: 121 }, (_, i): Pair => {
    const u: Pair = [Math.cos((i * Math.PI) / 60), Math.sin((i * Math.PI) / 60)];
    const s = Math.sqrt(v0 / ruler(V, u));
    return [s * u[0], s * u[1]];
  });
  const p = plane(230, 200, 170 / Math.max(1.6, Math.min(8, Math.max(...path.map(long)) * 1.1)));
  const [x, y] = p.at(from);
  const go = (u: number, v: number) => own.set({ from: [clamp(Math.round(u * 2) / 2, -1.5, 1.5), clamp(Math.round(v * 2) / 2, -1.5, 1.5)] });
  const most = longest(c, g, from);
  const zero = long(from) === 0;
  const worse = most > long(from) + 1e-6;
  return (
    <>
      <p>Your own machine: x′ = −x + cy and y′ = −gy. Pull the point to where the faults begin.</p>
      <div className="duo">
        <Board box={box} label={`The solution from (${num(from[0])}, ${num(from[1])}), ${zero ? "which stays there" : has ? "with the circle and the ellipse through its start" : "with the circle through its start"}`} over={<Grip svg={box} x={x} y={y} now={from[0]} min={-1.5} max={1.5} says={`(${num(from[0])}, ${num(from[1])})`} kind="a" label="Where the faults begin" move={(u, v) => go(...p.back(u, v))} nudge={(d, up) => (up ? go(from[0], from[1] + d / 2) : go(from[0] + d / 2, from[1]))} />}>
          <Axes p={p} />
          {!zero && <circle cx={230} cy={200} r={Math.round(10 * Math.hypot(x - 230, y - 200)) / 10} className="pl-fill pl-fill--none" />}
          {has && !zero && <path className="pl-fill" d={p.path(oval)} />}
          <path className="pl-line pl-line--b" d={p.path(path)} />
          <circle cx={p.at(now)[0]} cy={p.at(now)[1]} r={6} className="found" />
        </Board>
        <div className="duo__say" aria-live="polite" style={{ "--say": "19em" } as React.CSSProperties}>
          <p>
            <Machine c={c} g={g} />
          </p>
          <p>
            After the time <Scrub value={t} min={0} max={6} step={0.1} label="The time" show={(v) => dec(v, 1)} on={(v) => own.set({ t: Math.round(v * 10) / 10 })} />:
          </p>
          <p className="big">
            {zero ? "No fault, and none comes." : `The length went from ${num(long(from))} to ${num(long(now))}${has ? `, the better ruler from ${num(Math.sqrt(v0))} to ${num(Math.sqrt(ruler(V, now)))}` : ""}.`}
          </p>
          <p>
            {zero
              ? "Pull the point away from 0."
              : !has
                ? g === 0
                  ? "With g = 0 the second fault stays as it is. If it is not 0, what is still to come adds up to an infinite sum. So there is no such ruler."
                  : "With g below 0 a second fault grows, however small it begins. So no ruler falls along every solution other than 0."
                : worse
                  ? `${num(most) === num(long(from)) ? "On the way the usual length gets a little larger than at the start, by less than the rounded numbers show." : `The usual length reaches about ${num(most)} on the way, more than at the start.`} The solution leaves the circle, but it never leaves the ellipse.`
                  : "From this start the usual length never passes its first value. The better ruler falls all the time, as it does from every start other than 0."}
          </p>
        </div>
      </div>
    </>
  );
}

function Nearly({ c, g, from }: { c: number; g: number; from: Pair }) {
  const box = useRef<SVGSVGElement>(null);
  const p = plane(230, 200, 130);
  const { path, escapes } = nearly(c, g, from, { time: 30 });
  const last = path.at(-1)!;
  const plain = Array.from({ length: 401 }, (_, i) => apply(exp(times(i / 40, MACHINE(c, g))), from));
  const line = g > 0 ? border(c, g) : [];
  const has = g > 0;
  const go = (u: number, v: number) => own.set({ near: [clamp(Math.round(u * 20) / 20, -1.5, 1.5), clamp(Math.round(v * 20) / 20, -1.4, 1.4)] });
  const [x, y] = p.at(from);
  const zero = long(from) === 0;
  // The starts of this grid that are known to lie on the border: x stays 1 there.
  const onLine = from[0] === 1 && (c === 0 || from[1] === 0);
  const rests = !escapes && long(last) < 0.02;
  return (
    <>
      <p>Your machine is not quite linear: its true law is x′ = −x + cy + x² and y′ = −gy. The broken line is what the linear law says, the full one what happens.</p>
      <div className="duo">
        <Board box={box} label={`The true solution from (${num(from[0])}, ${num(from[1])}) ${escapes ? "runs away" : "stays near"}`} over={<Grip svg={box} x={x} y={y} now={from[0]} min={-1.5} max={1.5} says={`(${num(from[0])}, ${num(from[1])})`} kind="a" label="The start" move={(u, v) => go(...p.back(u, v))} nudge={(d, up) => (up ? go(from[0], from[1] + d / 20) : go(from[0] + d / 20, from[1]))} />}>
          <Axes p={p} />
          {has && <path className="pl-line" d={p.path(line)} />}
          <path className="pl-line pl-line--b pl-line--dash" d={p.path(plain)} />
          <path className="pl-line pl-line--b" d={p.path(path.filter((_, i) => i % 5 === 0 || i === path.length - 1))} />
        </Board>
        <div className="duo__say" aria-live="polite" style={{ "--say": "17em" } as React.CSSProperties}>
          <p>
            <Machine c={c} g={g} />
          </p>
          <p className="big">{zero ? "At the point of rest nothing happens." : escapes ? "It runs away." : rests ? "It comes to rest at 0." : has && !onLine ? "Not decided by the time 30." : "It does not come to rest at 0."}</p>
          <p>
            {!has
              ? "Not every solution of the linear law dies out, so the theorem says nothing about this machine."
              : !escapes && !rests
                ? onLine
                  ? "It begins on the grey line and tends to the second point of rest, (1, 0)."
                  : "The calculation stops at the time 30, and up to then it is not decided whether it comes to rest at 0 or runs away."
              : escapes
                ? "The linear law would have brought it back. But where x is large the term x² is not small any more, and it carries the solution away. That can happen even where the linear law falls from the first moment on. Begin nearer to 0."
                : "The start is small enough. The grey line, drawn from a calculation, divides: on the side of 0 everything comes to rest, on the other side everything runs away."}{" "}
            {has && rests && !zero && (c >= 4 ? "Look how close to 0 it runs. That there is some distance is what the theorem says, and not how large it is." : "Feed x more, and the line comes closer to 0.")}
          </p>
        </div>
      </div>
    </>
  );
}
