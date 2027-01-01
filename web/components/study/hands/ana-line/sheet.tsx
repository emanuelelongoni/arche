"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { cut, family, off, type Sheet as Paper } from "./paper";
import "./line.css";

const GIVEN = [
  { name: "A4", p: 297, q: 210 },
  { name: "a square", p: 1, q: 1 },
  { name: "letter paper", p: 279, q: 216 },
  { name: "a long strip", p: 60, q: 7 },
];
const minus = (n: number) => String(n).replace("-", "−");
const times = (n: number) => (n === 1 ? "once" : n === 2 ? "twice" : `${n} times`);

/** The reader's own sheet: two squares are cut off, or put on, and one number only changes its sign. */
export default function Sheet() {
  const [mine, setMine] = useState<Paper>({ p: 297, q: 210 });
  const [step, setStep] = useState(0);
  const { all, own } = family(mine, 6);
  const at = Math.min(all.length - 1, Math.max(0, own + step));
  const s = all[at];
  const rest = cut(s);
  const d = off(s);
  const take = (p: number, q: number) => (setMine({ p, q }), setStep(0));
  // The sheet lies on its long side. It fills the height, or the width if it is a long strip.
  const u = Math.min(230 / s.q, 620 / s.p);
  const [x, y] = [30, 30];
  const [W, H] = [s.p * u, s.q * u];
  const short = H;
  const side = (s.p - s.q) * u;
  return (
    <>
      <p>
        Your sheet is <Scrub value={mine.p} min={mine.q} max={420} px={4} label="Long side" on={(p) => take(p, mine.q)} /> long and <Scrub value={mine.q} min={1} max={mine.p} px={4} label="Short side" on={(q) => take(mine.p, q)} /> wide.
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.p === mine.p && g.q === mine.q)} on={(i) => take(GIVEN[i].p, GIVEN[i].q)} label="A sheet to begin with" />
      <div className="duo">
        <svg viewBox="0 0 680 290" className="art" role="img" aria-label={`A sheet of ${s.p} by ${s.q}`}>
          <rect className="a4" x={x} y={y} width={W} height={H} />
          {rest && (
            <>
              <path className="snip" d={`M${x + short} ${y}V${y + H}M${x + short} ${y + side}H${x + W}`} />
              <rect className="left-over" x={x + short} y={y + side} width={side} height={H - side} />
            </>
          )}
          {H * Math.SQRT2 < 640 && <path className="goal" d={`M${x + H * Math.SQRT2} ${y - 14}V${y + H + 14}`} />}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "12.5em" } as React.CSSProperties}>
          <p>
            {at === own ? "Your sheet" : at > own ? `Grown ${times(at - own)}` : `Cut ${times(own - at)}`}: {s.p} by {s.q}.
          </p>
          <p className="big">
            {s.p}² − 2 · {s.q}² = {minus(d)}
          </p>
          <p>
            It is too {d > 0 ? "long" : "short"}. The square of its ratio is {s.q === 1 ? Math.abs(d) : <span className="fr"><sup>{Math.abs(d)}</sup>⁄<sub>{s.q ** 2}</sub></span>} {d > 0 ? "above" : "below"} 2.
          </p>
          <p>
            {rest
              ? "Two squares can be cut off, and the green piece is left."
              : `Here the cutting ends: ${
                  s.p === s.q
                    ? "after one square nothing is left"
                    : s.p === 2 * s.q
                      ? "after one square a square is left, and after two nothing"
                      : s.p > 2 * s.q
                        ? `after the first square, one with the side ${s.p} − ${s.q} does not fit into the rest`
                        : "after two squares the piece that is left is longer the other way"
                }.`}
          </p>
        </div>
      </div>
      <p className="hands__acts">
        <button type="button" className="drill__link" disabled={!rest} onClick={() => setStep(at - own - 1)}>
          Cut two squares off
        </button>
        <button type="button" className="drill__link" disabled={at === all.length - 1} onClick={() => setStep(at - own + 1)}>
          Let it grow
        </button>
      </p>
      <div className="line-up">
        <table>
          <tbody>
            <tr>
              <th scope="row">sheet</th>
              {all.map((o, i) => (
                <td key={i} aria-current={i === at || undefined}>
                  {o.p} by {o.q}
                </td>
              ))}
            </tr>
            <tr>
              <th scope="row">
                <i>p</i>² − 2<i>q</i>²
              </th>
              {all.map((o, i) => (
                <td key={i} aria-current={i === at || undefined}>
                  {minus(off(o))}
                </td>
              ))}
            </tr>
          </tbody>
        </table>
      </div>
    </>
  );
}
