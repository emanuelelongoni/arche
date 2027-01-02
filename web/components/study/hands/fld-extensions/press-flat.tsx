"use client";

import { useRef, useState } from "react";
import { Scrub, signed } from "../kit";
import { Arrow, CX, CY, Name, Sheet, Tip, to } from "../lin-shared/sheet";
import { inverse, net, said, size, times, type Two, within } from "./pressing";
import "./press-flat.css";

const S = 32;
const MOST = 4;

/** The reader looks for a d with s² = d, and for a number x + ys, for which multiplication presses the plane onto a line. */
export default function PressFlat() {
  const svg = useRef<SVGSVGElement>(null);
  const [{ d, a, found }, set] = useState<{ d: number; a: Two; found: number[] }>({ d: 2, a: [1, 1], found: [] });
  const flat = (e: number, b: Two) => size(e, b) === 0 && (b[0] !== 0 || b[1] !== 0);
  const put = (e: number, b: Two) => set({ d: e, a: b, found: flat(e, b) && !found.includes(e) ? [...found, e].sort((p, q) => p - q) : found });
  const [x, y] = a;
  const as = times(d, a, [0, 1]);
  const n = size(d, a);
  const inv = inverse(d, a);
  const zero = !x && !y;
  const box = [CX / S, CY / S] as const;
  const shows = (v: Two) => (v[0] !== 0 || v[1] !== 0) && Math.abs(v[0]) < box[0] - 1 && Math.abs(v[1]) < box[1] - 1;
  const beyond = Math.abs(as[0]) > box[0] || Math.abs(as[1]) > box[1];
  // A name stands to the left of its arrow, or to the right where the left is nearer to the name of 1.
  const beside = ([p, q]: Two): Two => {
    const l = Math.hypot(p, q);
    const far = (k: number) => Math.hypot(p - (k * q * 24) / (l * S) - 1.34, q + (k * p * 24) / (l * S) + 0.67);
    return far(1) > 0.5 ? [-q, p] : [q, -p];
  };
  const draw = (l: [Two, Two]) => `M${to(l[0], S)}L${to(l[1], S)}`;
  return (
    <>
      <p>
        Let <i>s</i>² = <Scrub value={d} min={-2} max={9} label="The square of s" on={(v) => put(v, a)} /> and <i>a</i> = <Scrub value={x} min={-MOST} max={MOST} label="The rational part of a" on={(v) => put(d, [v, y])} /> {y < 0 ? "−" : "+"}{" "}
        <Scrub value={y} min={-MOST} max={MOST} label="How many s" show={(v) => signed(Math.abs(v))} on={(v) => put(d, [x, v])} />
        <i>s</i>. Pull the numbers, or the point <i>a</i>.
      </p>
      <div className="duo duo--even">
        <Sheet svg={svg} s={S} label={`The plane of the numbers x + ys with s² = ${signed(d)}, and its image under multiplication by ${said(a)}`}>
          {n !== 0 && net(d, a, ...box).map((l, i) => <path key={i} className="press-net" d={draw(l)} />)}
          {!n && !zero && <path className="press-line" d={draw(within([0, 0], a, ...box)!)} />}
          <svg x={0} y={0} width={480} height={420} viewBox="0 0 480 420">
            <Arrow v={as} s={S} kind="b" />
            <Arrow v={a} s={S} kind="a" />
          </svg>
          <circle cx={CX + S} cy={CY} r={6} className="press-one" />
          <Name v={[1, 0]} s={S} side={[0.5, -1]}>
            1
          </Name>
          {!zero && !(x === 1 && !y) && (
            <Name v={a} s={S} side={beside(a)}>
              <tspan fontStyle="italic">a</tspan>
            </Name>
          )}
          {shows(as) && !(as[0] === x && as[1] === y) && !(as[0] === 1 && !as[1]) && (
            <Name v={as} s={S} side={beside(as)}>
              <tspan fontStyle="italic">as</tspan>
            </Name>
          )}
          <Tip svg={svg} v={a} s={S} kind="a" name="The number a" most={MOST} on={(v) => put(d, v as Two)} />
        </Sheet>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
          <p className="lab">
            1 goes to {said(a)}, and <i>s</i> goes to <i>as</i> = {said(as)}{beyond ? ", beyond the edge" : ""}
          </p>
          {zero ? (
            <>
              <p className="big">Everything goes to 0.</p>
              <p>This is so for every choice of s², and it does not count: 0 has no inverse in any field.</p>
            </>
          ) : inv ? (
            <>
              <p className="big">Nothing is lost.</p>
              <p>A small square becomes a cell {Math.abs(n) === 1 ? "of the same area" : `with ${Math.abs(n)} times its area`}. The 1 is reached too, from {inv.under === 1 ? said(inv.top) : `(${said(inv.top)})/${inv.under}`}.</p>
            </>
          ) : (
            <>
              <p className="big">Pressed onto a line.</p>
              <p>Every multiple of {said(a)} lies on the dark line, and the 1 does not. So {said(a)} has no inverse here.</p>
            </>
          )}
          <p className="lab">{found.length ? `Pressed so far with s² = ${found.map(signed).join(", ")}` : "Not pressed yet"}</p>
        </div>
      </div>
    </>
  );
}
