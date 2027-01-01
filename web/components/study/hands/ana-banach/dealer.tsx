"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { Said } from "../ana-shared/plot";
import { dec } from "../numbers";
import { honest, trades } from "./near";

const money = (v: number) => dec(v, 2);

/** The prices of single fruit at the stall, and who can earn with them. */
export default function Dealer() {
  const [a, setA] = useState(40);
  const [b, setB] = useState(78);
  const [apple, pear] = [a / 20, b / 20];
  const rows = trades(apple, pear);
  const [low, high] = honest(apple);
  const some = low <= high + 1e-9;
  const best = rows.flatMap((r) => [
    { gain: r.unpack, says: `Buy the ${r.name} basket for ${money(r.buy)}, unpack it, and sell the fruit at your stall for ${money(r.fruit)}.` },
    { gain: r.pack, says: `Buy the fruit of the ${r.name} basket at your stall for ${money(r.fruit)}, and sell the basket to the dealer for ${money(r.sell)}.` },
  ]).sort((p, q) => q.gain - p.gain)[0];
  const earns = best.gain > 1e-9;
  return (
    <>
      <p>
        With you an apple costs <Scrub value={a} min={0} max={80} px={8} label="The price of an apple" show={(v) => money(v / 20)} on={setA} /> and a pear <Scrub value={b} min={0} max={140} px={8} label="The price of a pear" show={(v) => money(v / 20)} on={setB} />.
      </p>
      <div className="duo">
        <svg viewBox="0 0 460 250" className="art art--square" role="img" aria-label={`Your fruit for the first basket is worth ${money(rows[0].fruit)}, for the second ${money(rows[1].fruit)}.`}>
          {rows.map((r, i) => {
            const y = 60 + 110 * i;
            // 60 units to the coin, with the dealer's two prices near the middle.
            const at = (v: number) => Math.min(450, Math.max(10, 230 + 60 * (v - (r.buy + r.sell) / 2)));
            const off = r.unpack > 1e-9 || r.pack > 1e-9;
            return (
              <g key={r.name}>
                <path className="axis" d={`M10 ${y + 34}H450`} />
                <rect className="rl-wash" x={at(r.sell)} y={y} width={at(r.buy) - at(r.sell)} height="34" />
                <circle className={off ? "rl-dot--b" : "rl-dot"} cx={at(r.fruit)} cy={y + 34} r="8" />
                <text x={at(r.sell)} y={y + 58}>{money(r.sell)}</text>
                <text x={at(r.buy)} y={y + 58}>{money(r.buy)}</text>
                <text className="rl-left" x="10" y={y - 14}>
                  {r.apples} {r.apples > 1 ? "apples" : "apple"}, {r.pears} {r.pears > 1 ? "pears" : "pear"}: {money(r.fruit)}
                </text>
              </g>
            );
          })}
        </svg>
        <Said tall="12em">
          <p className="big">{earns ? `Somebody earns ${money(best.gain)}.` : "With a single basket nobody earns."}</p>
          <p>{earns ? best.says : "The dots stand for the fruit at your prices. Both lie between what the dealer pays for a basket and what the dealer takes for it."}</p>
          <p>{some ? "Which prices of a pear leave both dots in their boxes?" : "At this price of an apple no price of a pear leaves both dots in their boxes."}</p>
        </Said>
      </div>
    </>
  );
}
