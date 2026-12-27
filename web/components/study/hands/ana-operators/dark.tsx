"use client";

import { useRef, useState } from "react";
import { Grip } from "../kit";
import { dec } from "../numbers";
import { Board, plane } from "../ana-plane/parts";
import type { Pair } from "../ana-plane/two";
import "./operators.css";

/** Sticks, by the angle and the length. */
const STICKS: Pair[] = [[37, 2.4], [118, 1.3], [161, 3.1], [90, 1.9]];
const p = plane(230, 200, 62);
const along = (a: number, r: number, c: Pair = [0, 0]): Pair => [c[0] + r * Math.cos((a * Math.PI) / 180), c[1] + r * Math.sin((a * Math.PI) / 180)];
/** The shadow of the stick on a rail with the angle a. */
export const shadow = ([s, l]: Pair, a: number) => l * Math.abs(Math.cos(((a - s) * Math.PI) / 180));

/** A stick that one does not see. The reader turns a rail and reads the shadow. */
export default function Dark() {
  const [{ stick, a, most, light }, set] = useState({ stick: 0, a: 90, most: shadow(STICKS[0], 90), light: false });
  const box = useRef<SVGSVGElement>(null);
  const s = STICKS[stick];
  const now = shadow(s, a);
  const turn = (to: number) => {
    const n = ((Math.round(to) % 180) + 180) % 180;
    set((o) => ({ ...o, a: n, most: Math.max(o.most, shadow(STICKS[o.stick], n)) }));
  };
  /** The rail passes beside the stick, so that both can be seen. */
  const [e, f] = [along(s[0], s[1] / 2), along(s[0], -s[1] / 2)];
  const c = along(a - 90, 1.9);
  const foot = (q: Pair): Pair => along(a, q[0] * Math.cos((a * Math.PI) / 180) + q[1] * Math.sin((a * Math.PI) / 180), c);
  const [hx, hy] = p.at(along(a, 2.6, c));
  const back = (u: number, v: number) => {
    const [q, r] = p.back(u, v);
    return (Math.atan2(r, q) * 180) / Math.PI + (Math.atan2(1.9, 2.6) * 180) / Math.PI;
  };
  return (
    <div className="duo">
      <Board box={box} label={light ? "The stick, a rail, and the shadow on it" : "A dark room with a rail, and a shadow on it"} over={<Grip svg={box} x={hx} y={hy} now={a} min={0} max={179} says={`${a} degrees`} kind="b" label="Turn the rail" move={(u, v) => turn(back(u, v))} nudge={(d) => turn(a + d)} />}>
        {!light && <rect width={460} height={400} className="dark-room" />}
        <path className="pl-line" d={p.path([along(a, -5, c), along(a, 5, c)])} />
        {light && (
          <>
            <path className="pl-line pl-line--dash" d={`${p.path([e, foot(e)])}${p.path([f, foot(f)])}`} />
            <path className="dark-stick" d={p.path([e, f])} />
          </>
        )}
        <path className="dark-shadow" d={p.path([foot(e), foot(f)])} />
      </Board>
      <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
        <p className="big">The shadow is {dec(now)} long.</p>
        <p>The longest one so far was {dec(most)}.</p>
        <p>
          {!light
            ? "Turn the rail. How long is the stick? When you are sure, put on the light."
            : Math.abs(now - s[1]) < 0.006
              ? `The stick is ${dec(s[1])} long, and this rail shows all of it.`
              : `The stick is ${dec(s[1])} long. ${most > s[1] - 0.006 ? "You have seen all of it." : "None of your rails showed all of it."} No rail shows more.`}
        </p>
        <p className="hands__acts">
          <button type="button" className="drill__link" onClick={() => set((o) => ({ ...o, light: !o.light }))}>
            {light ? "Put out the light" : "Put on the light"}
          </button>
          <button type="button" className="drill__link" onClick={() => set((o) => { const k = (o.stick + 1) % STICKS.length; return { ...o, stick: k, light: false, most: shadow(STICKS[k], o.a) }; })}>
            Another stick
          </button>
        </p>
      </div>
    </div>
  );
}
