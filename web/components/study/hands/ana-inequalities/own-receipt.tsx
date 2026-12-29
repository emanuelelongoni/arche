"use client";

import { useState } from "react";
import { Choose, signed } from "../kit";
import { better, bill, extremes } from "./products";
import "./inequalities.css";

const RECEIPTS = [
  { name: "the wet receipt", a: [2, 3, 5, 9], b: [4, 1, 6, 2] },
  { name: "two equal prices", a: [2, 5, 5, 9], b: [4, 6, 1, 2] },
  { name: "with a refund", a: [-3, 2, 5, 9], b: [6, 1, 4, 2] },
];
const [W, GAP, L] = [92, 14, 30];
const UNIT = 24;

/** Four lines of a receipt as columns: the price is the height, the quantity the number of pieces. Two chosen lines exchange their quantities. */
export default function OwnReceipt() {
  const [at, setAt] = useState(0);
  const { a } = RECEIPTS[at];
  const [b, setB] = useState(RECEIPTS[0].b);
  const [held, setHeld] = useState<number | null>(null);
  const [said, setSaid] = useState<number | null>(null);
  const total = bill(a, b);
  const [least, most] = extremes(a, b);
  const start = (i: number) => (setAt(i), setB(RECEIPTS[i].b), setHeld(null), setSaid(null));
  const take = (i: number) => {
    if (held === null || held === i) return setHeld(held === i ? null : i);
    const next = b.map((v, k) => (k === i ? b[held] : k === held ? b[i] : v));
    setSaid(bill(a, next) - total);
    setB(next);
    setHeld(null);
  };
  const DEEP = Math.min(...a) < 0 ? 3.4 : 0.4;
  const FLOOR = 340 - DEEP * UNIT;
  const Y = (v: number) => FLOOR - v * UNIT;
  return (
    <>
      <Choose names={RECEIPTS.map((r) => r.name)} at={at} on={start} label="Receipts" />
      <div className="duo">
        <svg viewBox="0 0 460 380" className="art art--square" role="group" aria-label={`Four lines of the receipt. ${a.map((x, i) => `Price ${signed(x)}, quantity ${b[i]}`).join(". ")}`}>
          {a.map((x, i) => {
            const left = L + i * (W + GAP);
            const w = W / 6;
            return (
              <g
                key={i}
                role="button"
                tabIndex={0}
                aria-pressed={held === i}
                aria-label={`The line with the price ${signed(x)} and the quantity ${b[i]}`}
                className="ai-column"
                onClick={() => take(i)}
                onKeyDown={(e) => {
                  if (e.key !== "Enter" && e.key !== " ") return;
                  e.preventDefault();
                  take(i);
                }}
              >
                <rect x={left - 5} y={Y(10) + (DEEP > 1 ? 8 : 0)} width={W + 10} height={(10 + DEEP) * UNIT + (DEEP > 1 ? 24 : 32)} rx={8} className={held === i ? "ai-frame ai-frame--on" : "ai-frame"} />
                {Array.from({ length: b[i] }, (_, k) => (
                  <rect key={k} x={left + (W - b[i] * w) / 2 + k * w + 1} y={Math.min(Y(x), FLOOR)} width={w - 2} height={Math.abs(x) * UNIT} className={x < 0 ? "ai-wash--b" : "ai-block"} />
                ))}
                <text x={left + W / 2} y={x < 0 ? Y(0) - 8 : Y(x) - 8}>
                  {signed(x)}
                </text>
                <text x={left + W / 2} y={FLOOR + DEEP * UNIT + 18}>
                  × {b[i]}
                </text>
              </g>
            );
          })}
          <path className="axis" d={`M${L - 5} ${FLOOR}H${L + 4 * W + 3 * GAP + 5}`} pointerEvents="none" />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "14em" } as React.CSSProperties}>
          <p>{a.map((x, i) => `${x < 0 ? `(${signed(x)})` : x} · ${b[i]}`).join(" + ")}</p>
          <p className="big">The bill is {signed(total)}.</p>
          <p>
            {held !== null
              ? "And with which other line should it change places?"
              : said === null
                ? "Choose a line, and then a second one."
                : said === 0
                  ? "This swap has changed nothing."
                  : `This swap has made the bill ${Math.abs(said)} ${said > 0 ? "higher" : "lower"}.`}
          </p>
          {total === most && <p>No pairing gives a higher bill.</p>}
          {total === least && <p>No pairing gives a lower bill.</p>}
          {total !== most && total !== least && said !== null && held === null && better(a, b) && <p>There is still a line with a higher price and a smaller quantity than another one.</p>}
        </div>
      </div>
    </>
  );
}
