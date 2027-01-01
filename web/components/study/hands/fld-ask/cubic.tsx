"use client";

import { useState } from "react";
import { Frac, Scrub, signed } from "../kit";
import { cubic } from "../fld-adjoin/quartic-roots";
import { wholeRoots } from "../fld-draw/draw";
import { others } from "./ask";
import "../fld-between/between.css";

const gcd = (a: number, b: number): number => (b ? gcd(b, a % b) : Math.abs(a));
/** A polynomial in a of degree at most 2, with fractions as coefficients. */
const Show = ({ c }: { c: number[][] }) => {
  const list = c.map(([n, d], k) => { const g = gcd(n, d); return { n: Math.abs(n / g), d: d / g, minus: n < 0, v: ["a²", "a", ""][k] }; }).filter((t) => t.n);
  return <>{list.map((t, k) => <span key={k}>{t.minus ? (k ? " − " : "−") : k ? " + " : ""}{t.d === 1 ? (t.n === 1 && t.v ? "" : t.n) : <Frac n={t.n} d={t.d} />}<i>{t.v}</i></span>)}</>;
};

/** The reader changes a cubic x³ + px + q and sees whether one root knows the other two. */
export default function Cubic() {
  const [p, setP] = useState(-7);
  const [q, setQ] = useState(7);
  const { D, d, square, b } = others(p, q);
  const real = cubic(0, p, q).sort((x, y) => x - y);
  const whole = wholeRoots([q, p, 0, 1]);
  const pair = (() => {
    if (D >= 0) return null;
    const r = real[0];
    return [-r / 2, Math.sqrt(Math.max(0, p + (3 * r * r) / 4))];
  })();
  const at: number[][] = pair ? [[real[0], 0], [pair[0], pair[1]], [pair[0], -pair[1]]] : real.map((x) => [x, 0]);
  const far = Math.max(2, ...at.map(([x, y]) => Math.max(Math.abs(x), 2.4 * Math.abs(y))));
  const px = ([x, y]: number[]) => [170 + (150 * x) / far, 80 - (150 * y) / far];
  const good = square && !whole.length;
  return (
    <>
      <p>
        <i>x</i>³ + <i>px</i> + <i>q</i> = 0 with <i>p</i> = <Scrub value={p} min={-13} max={6} label="The coefficient p" on={setP} /> and <i>q</i> = <Scrub value={q} min={-13} max={13} label="The coefficient q" on={setQ} />.
      </p>
      <svg viewBox="0 0 340 160" className="art" role="img" aria-label={good ? "The three roots. An arrow leads from each to the value of the first formula there" : "The three roots"}>
        <path d="M8 80H332" className="btw__axis" />
        <path d="M170 8V152" className="btw__line" style={{ opacity: 0.5 }} />
        {/* From each root to the value of the first formula there. */}
        {good && at.length === 3 && [[0, 2], [2, 1], [1, 0]].map(([i, k]) => {
          const [[x, y], [u]] = [px(at[i]), px(at[k])];
          const s = u > x ? 1 : -1;
          const h = s * (18 + Math.abs(u - x) * 0.3);
          return <path key={i} d={`M${x} ${y - s * 9}Q${(x + u) / 2} ${y - 1.5 * h} ${u} ${y - s * 10}m${-s * 9} ${-s * 5}l${s * 9} ${s * 5}l${s * 2} ${-s * 10}`} className="btw__arrow" />;
        })}
        {at.map((z, k) => <circle key={k} cx={px(z)[0]} cy={px(z)[1]} r={6} className="btw__root" />)}
      </svg>
      <div aria-live="polite">
        <p className="big">
          <i>D</i> = {signed(D)}{D === 0 ? "." : square ? <> = {d}², a square.</> : ", not a square."}
        </p>
        <p>
          {D === 0
            ? <>{p || q ? "Two roots are equal." : "All three roots are 0."} Take another equation.</>
            : whole.length
              ? <>The equation has the whole root {signed(whole[0])}, so the polynomial is reducible.</>
              : square
                ? <>If <i>a</i> is one root, the others are <Show c={b[0]} /> and <Show c={b[1]} />. The arrows follow the first formula.</>
                : <>{D > 0 ? "All three roots are real" : "Only one root is real"}. No root is a polynomial in another one with rational coefficients.</>}
        </p>
      </div>
    </>
  );
}
