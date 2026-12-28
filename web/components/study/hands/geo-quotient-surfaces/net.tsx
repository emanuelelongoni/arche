"use client";

import { useState, type ReactNode } from "react";
import { Choose, Scrub, kept } from "../kit";
import { MIDDLE, NAMES, along, balances, beside, contacts,  invariant, knots, solid, total, type Knot, type Solid, type V3 } from "./solids";
import "./net.css";

const mine = kept({ which: 1, n: 5, turn: 25 });
const TILT = (24 * Math.PI) / 180;
const px = (v: number) => Math.round(v * 100) / 100;
const same = (a: Knot, b: Knot) => a.arm === b.arm && a.m === b.m;

/** Seen from the front and a little from above: right, up, and towards the eye. */
function seen([x, y, z]: V3, turn: number): V3 {
  const a = (turn * Math.PI) / 180;
  const [u, v] = [x * Math.cos(a) - y * Math.sin(a), x * Math.sin(a) + y * Math.cos(a)];
  return [u, z * Math.cos(TILT) + v * Math.sin(TILT), z * Math.sin(TILT) - v * Math.cos(TILT)];
}

function Picture({ s, turn, arm }: { s: Solid; turn: number; arm: number }) {
  const at = (v: V3) => {
    const [x, y] = seen(v, turn);
    return [px(150 + 118 * x), px(142 - 118 * y)];
  };
  const front = s.faces.filter((f) => seen(f.normal, turn)[2] > 1e-6);
  const visible = (v: V3) => front.some((f) => Math.abs((v[0] - f.at[0]) * f.normal[0] + (v[1] - f.at[1]) * f.normal[1] + (v[2] - f.at[2]) * f.normal[2]) < 1e-9);
  const axis = arm < 0 ? null : (s.poles[arm].at.find(visible) ?? s.poles[arm].at[0]);
  const long = axis && 1.32 / Math.hypot(...axis);
  const [p, q] = axis && long ? [at(axis.map((c) => c * long) as V3), at(axis.map((c) => -c * long) as V3)] : [];
  return (
    <svg className="art art--square sn-solid" viewBox="0 0 300 290" role="img" aria-label={`${s.name}, with its poles`}>
      {s.edges.map(([u, v], i) => !(front.some((f) => f.corners.includes(u) && f.corners.includes(v))) && <path key={i} className="sn-back" d={`M${at(u)}L${at(v)}`} />)}
      {p && q && <path className="sn-axis" d={`M${p}L${q}`} />}
      {front.map((f, i) => (
        <path key={i} className="sn-face" d={`M${f.corners.map(at).join("L")}Z`} />
      ))}
      {axis && p && visible(axis) && <path className="sn-axis" d={`M${at(axis)}L${p}`} />}
      {s.poles.map((o, j) =>
        o.at.map((v, i) => {
          const [x, y] = at(v);
          return visible(v) && <circle key={`${j},${i}`} className={`sn-${j}`} data-dim={(arm >= 0 && arm !== j) || undefined} cx={x} cy={y} r={arm === j ? 8 : 5.5} />;
        }),
      )}
    </svg>
  );
}

/** Where the knots stand: the first arm upwards, the second to the left, the third to the right. With two arms, one chain. */
function placed(s: Solid) {
  const two = s.poles.length === 2;
  const side = two ? [-1, 1] : [0, -1, 1];
  const [left, right] = two ? [s.poles[0].n, s.poles[1].n] : [s.poles[1].n, s.poles[2].n];
  const step = Math.min(66, 430 / (left + right));
  const x0 = 240 + ((left - right) * step) / 2;
  return {
    step,
    at: (k: Knot): [number, number] => {
      if (k.arm < 0) return [px(x0), 170];
      const far = s.poles[k.arm].n - k.m;
      return side[k.arm] ? [px(x0 + side[k.arm] * far * step), 170] : [px(x0), px(170 - far * 66)];
    },
    beyond: (arm: number): [number, number] => (side[arm] ? [px(x0 + side[arm] * s.poles[arm].n * step), 170] : [px(x0), 38]),
  };
}

const Power = ({ m, drawn }: { m: number; drawn?: boolean }) =>
  drawn ? (
    <>
      g
      {m > 1 && (
        <tspan dy={-6} fontSize={12}>
          {m}
        </tspan>
      )}
    </>
  ) : (
    <i>
      g{m > 1 && <sup>{m}</sup>}
    </i>
  );

function Net({ s, at, on, orders }: { s: Solid; at: Knot; on: (k: Knot) => void; orders?: number[] }) {
  const { at: place, beyond, step } = placed(s);
  const all = knots(s);
  const r = Math.min(20, step / 2 - 3);
  return (
    <svg className="art art--square sn-net" viewBox="0 0 480 214" aria-label="The net">
      {all.map((k) => beside(s, k).map((b) => <path key={`${k.arm},${k.m},${b.arm},${b.m}`} className="sn-thread" d={`M${place(k)}L${place(b)}`} />))}
      {orders &&
        s.poles.map((_, arm) => {
          const c = contacts(s, orders, { arm, m: 1 });
          if (!c) return null;
          const [[x, y], [u, v]] = [place({ arm, m: 1 }), beyond(arm)];
          return (
            <g key={arm} className="sn-curve">
              <path d={`M${x} ${y}L${u} ${v}`} />
              <rect x={u - 8} y={v - 8} width={16} height={16} transform={`rotate(45 ${u} ${v})`} />
              {c > 1 && <text x={u} y={v + 30}>{`${c} times`}</text>}
            </g>
          );
        })}
      {all.map((k) => {
        const [x, y] = place(k);
        const name = k.arm < 0 ? "The line in the middle" : `Line ${k.m} of the arm for ${s.poles[k.arm].of}`;
        return (
          <g key={`${k.arm},${k.m}`} role="button" tabIndex={0} aria-label={name} aria-pressed={same(k, at)} className="sn-knot" transform={`translate(${x} ${y})`} onClick={() => on(k)} onKeyDown={(e) => (e.key === "Enter" || e.key === " ") && (e.preventDefault(), on(k))}>
            <rect className="hit" x={-step / 2} y={-28} width={step} height={56} />
            <circle className={k.arm < 0 ? "sn-mid" : `sn-${k.arm}`} r={r} />
            <text y={6}>{orders ? along(s, orders, k) : k.arm < 0 ? "−e" : <Power m={k.m} drawn />}</text>
          </g>
        );
      })}
    </svg>
  );
}

const times = (c: number) => (c === 1 ? "once" : `with ${c} contacts`);

function Lines({ s, k }: { s: Solid; k: Knot }): ReactNode {
  const lengths = s.poles.map((p) => p.n - 1);
  const count = `${lengths.reduce((a, b) => a + b, 1)} lines in all, for ${2 * s.order} matrices.`;
  if (k.arm < 0)
    return (
      <>
        <p>The sphere of the directions, folded together by the {s.order} rotations. {s.poles.length === 3 ? "Three corners were left on it, and each is repaired by an arm." : "Two corners were left on it, one at each end of the axis, and so there is one long chain and no fork."}</p>
        <p>Here stands −e, which turns nothing. {count}</p>
      </>
    );
  const { n, of, one, at } = s.poles[k.arm];
  const angle = (360 * k.m) / n;
  return (
    <>
      <p>
        {at.length === 1 ? `One pole, ${of}.` : `The ${at.length} ${of} have become one point.`} About {one} there are {n} positions in a full turn, so the corner is repaired by {n - 1} {n === 2 ? "line" : "lines"}.
      </p>
      <p>
        Here stands <Power m={k.m} />, a turn by {Number.isInteger(angle) ? angle : `${k.m}/${n} of 360`}°. Its kind has {at.length === 1 ? "one matrix" : `${at.length} matrices, one for each of these poles`}. {count}
      </p>
    </>
  );
}

function Orders({ s, e, k }: { s: Solid; e: number[]; k: Knot }): ReactNode {
  if (!e.some(Boolean)) return <p>F is the constant 1. It is zero nowhere, so there is no curve, and all orders are 0. Pull one of the exponents.</p>;
  if (!invariant(s, e)) return <p>Some of the matrices multiply this F by a number other than 1. So it has two values on one orbit, and it is no function on the surface. Change an exponent.</p>;
  const v = along(s, e, k);
  const near = beside(s, k).map((b) => along(s, e, b));
  const sum = near.reduce((a, b) => a + b, 0);
  const c = contacts(s, e, k);
  const squares = knots(s).reduce((a, x) => a + along(s, e, x) ** 2, 1);
  return (
    <>
      <p>
        F has degree {total(s, e)}. On the marked line twice the order is {2 * v}, and {near.length > 1 ? `the neighbours give ${near.join(" + ")} = ${sum}` : near.length ? `the neighbour gives ${sum}` : "there is no neighbour"}. {c ? `The missing ${c} is the curve F = 0, which comes here ${times(c)}.` : "Nothing is missing, and the curve F = 0 does not come here."}
      </p>
      {balances(s, e) ? (
        <p>
          <b>Give the curve a knot of its own, with the weight 1, and the net is balanced everywhere.</b> The squares of all weights add up to {squares}, the number of matrices.
        </p>
      ) : (
        <p>{s.poles.length === 3 && s.poles[1].n === 2 ? "For a flat polygon no product of these three forms leaves a net that one knot of weight 1 would balance." : "One more knot of weight 1 would not balance this net. For another F it does."}</p>
      )}
    </>
  );
}

/** A solid, its poles, and the net of the lines over the one bad point. With show=orders the reader makes an invariant and sees its orders. */
export default function NetOfSolid({ show = "lines" }: { show?: string }) {
  const { which, n, turn } = mine.use();
  const s = solid(which, n);
  const orders = show === "orders";
  const [at, go] = useState<Knot>(orders ? { arm: 2, m: 1 } : { arm: 2, m: 2 });
  const [e, raise] = useState([0, 0, 2]);
  const k = knots(s).find((x) => same(x, at)) ?? MIDDLE;
  const mineE = e.slice(0, s.poles.length);
  const ok = mineE.some(Boolean) && invariant(s, mineE);
  return (
    <>
      <Choose names={NAMES} at={which} on={(i) => mine.set({ which: i })} label="Which solid" />
      <div className="sn">
        <div>
          <Picture s={s} turn={turn} arm={k.arm} />
          <label className="zoom">
            Turn it
            <input type="range" min={0} max={360} step={1} value={turn} onChange={(x) => mine.set({ turn: Number(x.target.value) })} />
          </label>
        </div>
        <div>
          <Net s={s} at={k} on={go} orders={orders ? (ok || !mineE.some(Boolean) ? mineE : undefined) : undefined} />
          <p className="sn-ask">
            {which > 2 && (
              <>
                With <Scrub value={n} min={3} max={6} px={26} label="Number of corners" on={(v) => mine.set({ n: v })} /> corners.{" "}
              </>
            )}
            {orders ? (
              <>
                F ={" "}
                {s.poles.map((p, j) => (
                  <span key={j} className="sn-form">
                    F<sub>{j + 1}</sub>
                    <sup>
                      <Scrub value={e[j]} min={0} max={6} px={22} label={`Exponent of the form that is zero at ${p.of}`} on={(v) => raise(e.map((x, i) => (i === j ? v : x)))} />
                    </sup>{" "}
                  </span>
                ))}
              </>
            ) : (
              "Press a knot. Every arm has a g of its own."
            )}
          </p>
          {orders && <p className="sn-key">
              {s.poles.map((p, j) => (
                <span key={j}>
                  F<sub>{j + 1}</sub> is zero at {p.at.length === 1 ? p.of : `the ${p.at.length} ${p.of}`}
                  {j < s.poles.length - 1 ? ", " : "."}
                </span>
              ))}
            </p>}
          <div className="duo__say" aria-live="polite" style={{ "--say": orders ? "11em" : "10.5em" } as React.CSSProperties}>
            {orders ? <Orders s={s} e={mineE} k={k} /> : <Lines s={s} k={k} />}
          </div>
        </div>
      </div>
    </>
  );
}
