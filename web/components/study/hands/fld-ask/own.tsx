"use client";

import { type ReactNode, useEffect, useState } from "react";
import { Scrub, kept, signed } from "../kit";
import { GROUPS, PERMUTATIONS, PRIMES, pattern } from "./ask";
import { FAR, FIRST, type Own, discriminant, equal, factors, numbers, resolvent, roots, size, sums, symmetries, together, which } from "./quartic";
import { wholeRoots } from "../fld-draw/draw";
import "./ask.css";
import "../fld-between/between.css";

const KEY = "arche.own-equation";
const own = kept(FIRST);
const load = () => {
  try {
    const f = JSON.parse(localStorage.getItem(KEY) ?? "null");
    if (f && [f.p, f.q, f.r].every((a) => Number.isInteger(a) && Math.abs(a) <= FAR)) own.set({ p: f.p, q: f.q, r: f.r });
  } catch {
    // Without a place to keep it, each visit begins with the first equation.
  }
};
const save = (change: Partial<Own>) => {
  own.set(change);
  try {
    localStorage.setItem(KEY, JSON.stringify(own.now()));
  } catch {
    // It is kept while the page is open.
  }
};

/** A polynomial, the constant term first. */
const Poly = ({ c, v = "x" }: { c: number[]; v?: string }) => {
  const list = c.map((a, k) => ({ a, k })).filter((t) => t.a).reverse();
  return <>{list.map(({ a, k }, i) => <span key={k}>{a < 0 ? (i ? " − " : "−") : i ? " + " : ""}{k && Math.abs(a) === 1 ? "" : Math.abs(a)}{k > 0 && <i>{v}</i>}{k > 1 && <sup>{k}</sup>}</span>)}</>;
};
const list = (parts: ReactNode[]) => parts.map((n, i) => <span key={i}>{i ? ", " : ""}{n}</span>);
const NAMES = ["all permutations", "the even permutations", "the symmetries of a square", "the quarter turns of a square", "the identity and the three double exchanges"];

function Sums({ f }: { f: Own }) {
  const P = sums(f, 13);
  return (
    <>
      <div className="ask__sums">
        {P.map((s, n) => n > 0 && <span key={n} data-on={PRIMES.includes(n) || undefined}><small>{n}</small>{signed(s)}</span>)}
      </div>
      <p>Below each <i>n</i> stands the sum of the <i>n</i>th powers of the four roots. At the primes 2, 3, 5, 7, 11 and 13 it is a multiple of the prime.</p>
    </>
  );
}
function Even({ f }: { f: Own }) {
  const D = discriminant(f);
  const d = Math.round(Math.sqrt(Math.abs(D)));
  const yes = d * d === D;
  return (
    <>
      <p className="big"><i>D</i> = {signed(D)}{yes ? <> = {d}², a square.</> : ", not a square."}</p>
      <p>{yes ? "All symmetries of your equation are even." : "Some symmetry of your equation is odd."} {D < 0 ? "Two roots are real and two are not." : "The number of real roots is 0 or 4."}</p>
    </>
  );
}
function Three({ f }: { f: Own }) {
  const c = resolvent(f);
  const whole = wholeRoots(c);
  return (
    <>
      <p className="big"><Poly c={c} v="y" /></p>
      <p>
        The three values <i>α</i>₁<i>α</i>₂ + <i>α</i>₃<i>α</i>₄, <i>α</i>₁<i>α</i>₃ + <i>α</i>₂<i>α</i>₄ and <i>α</i>₁<i>α</i>₄ + <i>α</i>₂<i>α</i>₃ are its roots.{" "}
        {whole.length === 0 ? "None of them is rational. So every one is moved by some symmetry." : whole.length === 1 ? <>Exactly one is rational, {signed(whole[0])}. Every symmetry keeps it, and some symmetry exchanges the other two.</> : <>All are rational: {list(whole.map(signed))}. No symmetry moves any of them.</>}
      </p>
    </>
  );
}
function Group({ f }: { f: Own }) {
  const g = which(f);
  return (
    <>
      <p className="big">{size(g)} symmetries: {NAMES[g]}.</p>
      <p>The cubic is <Poly c={resolvent(f)} v="y" />, and the discriminant is {signed(discriminant(f))}.</p>
    </>
  );
}
function Primes({ f }: { f: Own }) {
  const seen = new Map<string, number[]>();
  const silent: number[] = [];
  for (const p of PRIMES) {
    const d = pattern([f.r, f.q, f.p, 0, 1], p);
    if (d) seen.set(d.join(" + "), [...(seen.get(d.join(" + ")) ?? []), p]);
    else silent.push(p);
  }
  return (
    <>
      <table className="ask__table">
        <tbody>
          {[...seen].sort(([a], [b]) => (a < b ? 1 : -1)).map(([d, at]) => <tr key={d}><td>{d}</td><td>{at.join(", ")}</td></tr>)}
        </tbody>
      </table>
      <p>On the left are the degrees of the factors, on the right the primes below 100 that show them.{silent.length > 0 && <> Two roots are equal modulo {silent.join(", ")}.</>} The group has {size(which(f))} elements.</p>
    </>
  );
}
function Table({ f }: { f: Own }) {
  const G = symmetries(f, roots(f)).map((s) => s.join());
  return (
    <>
      <div className="ask__all">
        {PERMUTATIONS.map((s) => <span key={s.join()} data-on={G.includes(s.join()) || undefined}>{s.map((a) => a + 1).join("")}</span>)}
      </div>
      <p>The {G.length} dark rows are the table, {G.length === 24 ? "and no order is missing" : `out of 24 orders`}. The polynomial <i>m</i> has the degree {G.length}.</p>
    </>
  );
}
const SHOW = { sums: Sums, even: Even, three: Three, group: Group, primes: Primes, table: Table };

/** An equation of the reader's own. Each reading on the group of an equation says what its theorem gives for it. */
export default function OwnEquation({ show = "sums" }: { show?: keyof typeof SHOW }) {
  const f = own.use();
  const [open, setOpen] = useState(false);
  useEffect(load, []);
  const put = (change: Partial<Own>) => (save(change), setOpen(false));
  const D = discriminant(f);
  // The question of the three pairings needs different roots, but no irreducible equation.
  const split = show === "sums" || show === "three" ? null : factors(f);
  const at = roots(f);
  const far = Math.max(1.2, ...at.map(([x, y]) => Math.max(Math.abs(x) / 2, Math.abs(y))));
  const px = ([x, y]: number[]) => [170 + (62 * x) / far, 80 - (62 * y) / far];
  const points = at.map(px);
  const labels = numbers(points, 80, 170);
  const close = D ? together(labels, at) : [];
  const Say = SHOW[show];
  const bad = show !== "sums" && (D === 0 || split);
  return (
    <>
      <p>
        <i>x</i>⁴ + <i>px</i>² + <i>qx</i> + <i>r</i> with <i>p</i> = <Scrub value={f.p} min={-FAR} max={FAR} label="The coefficient p" on={(p) => put({ p })} />, <i>q</i> = <Scrub value={f.q} min={-FAR} max={FAR} label="The coefficient q" on={(q) => put({ q })} /> and <i>r</i> = <Scrub value={f.r} min={-FAR} max={FAR} label="The coefficient r" on={(r) => put({ r })} />
      </p>
      <svg viewBox="0 0 340 160" className="art" role="img" aria-label="The four roots in the plane of the complex numbers, with their numbers">
        <path d="M8 80H332" className="btw__axis" />
        <path d="M170 8V152" className="btw__axis" />
        {points.map(([x, y], k) => <circle key={k} cx={x} cy={y} r={6} className="btw__root" />)}
        {labels.map(({ text, x, y }) => <text key={text} x={x} y={y} textAnchor="middle" className="ask__no">{text}</text>)}
      </svg>
      {close.length > 0 && <p>All roots are different, but some lie close together in the picture. About: {list(close.map(({ n, value }) => <><i>α</i><sub>{n}</sub> = {value}</>))}.</p>}
      {equal(f, at).map((s) => <p key={s}>{s}</p>)}
      <div aria-live="polite">
        {bad ? (
          <p>{split ? <>This one is reducible: ({<Poly c={split[0]} />})({<Poly c={split[1]} />}). Take another.</> : "Two roots are equal. Take another."}</p>
        ) : open ? (
          <Say f={f} />
        ) : (
          <button type="button" className="ask__show" onClick={() => setOpen(true)}>Show</button>
        )}
      </div>
    </>
  );
}
