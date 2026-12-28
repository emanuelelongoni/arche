"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { gcd } from "../numbers";
import { list, onRing, pressed } from "../comb-nets/board";
import { allowed, families, same, units } from "./lens";
import "./lens.css";

const KINDS = { own: "", same: "the same space", open: "the squares are silent", not: "cannot be deformed into it" };
type Kind = keyof typeof KINDS;

/** The numbers q for one p as hours of a clock. Pressing one shows which others give the same space, and with `show=square` which are excluded by the squares. */
export default function Clock({ show = "same", p: first = "5" }: { show?: "same" | "square"; p?: string }) {
  const [{ p, q }, put] = useState({ p: Number(first), q: 1 });
  const AT = onRing(p, 145, 200, 180);
  const twins = same(p, q);
  const may = allowed(p, q);
  const kind = (r: number): Kind | "off" => (gcd(r, p) > 1 ? "off" : r === q ? "own" : twins.includes(r) ? "same" : show === "same" || may.includes(r) ? "open" : "not");
  const all = units(p);
  const not = all.filter((r) => kind(r) === "not");
  const open = all.filter((r) => kind(r) === "open");
  const others = twins.filter((r) => r !== q).map(String);
  const count = families(p).length;
  const keys: Kind[] = show === "same" ? ["same"] : ["same", "open", "not"];
  return (
    <>
      <p className="hands__line">
        p = <Scrub value={p} min={3} max={17} label="The number p" on={(v) => put({ p: v, q: 1 })} />. Press a number q.
      </p>
      <div className="duo">
        <svg viewBox="0 0 400 360" className="art art--square" role="group" aria-label={`The remainders modulo ${p}`}>
          <circle cx={200} cy={180} r={145} className="hours__ring" />
          {AT.map(([x, y], r) => {
            const k = kind(r);
            return (
              <g key={r} transform={`translate(${x} ${y})`} className={`hour hour--${k}`} {...(k === "off" ? {} : { ...pressed(() => put({ p, q: r })), "aria-pressed": k === "own", "aria-label": `q = ${r}${KINDS[k] && show === "square" ? `, ${KINDS[k]}` : k === "same" ? ", the same space" : ""}` })}>
                <circle r={21} />
                <text y={6.5}>{r}</text>
              </g>
            );
          })}
        </svg>
        <div>
          <div className="duo__say" aria-live="polite" style={{ "--say": show === "same" ? "9em" : "12em" } as React.CSSProperties}>
            <p className="lab">
              {show === "same" ? `q and −q, and the numbers r with qr = 1 or qr = −1` : `the numbers k²·${q} and −k²·${q}: ${may.join(", ")}`}
            </p>
            <p className="big">
              L({p}, {q}) {others.length ? `is also ${list(others.map((r) => `L(${p}, ${r})`))}.` : "stands alone."}
            </p>
            {show === "same" ? (
              <p>
                For p = {p} the numbers fall into {count} {count === 1 ? "family" : "families"}: {list(families(p).map((f) => `{${f.join(", ")}}`))}.
              </p>
            ) : (
              <p>
                {not.length ? `It cannot be deformed into the space for q = ${list(not.map(String))}.` : "The squares exclude nothing here."} {open.length ? `About q = ${list(open.map(String))} they say nothing.` : not.length ? "So every question is decided." : ""}
              </p>
            )}
          </div>
          <p className="key-row">
            {keys.map((k) => (
              <span key={k}>
                <svg viewBox="-13 -13 26 26" className={`hour hour--${k}`} aria-hidden="true">
                  <circle r={10} />
                </svg>
                {KINDS[k]}
              </span>
            ))}
          </p>
        </div>
      </div>
    </>
  );
}
