"use client";

import { useState } from "react";
import { Pieces, Say } from "../prob-shared/parts";
import { READINGS, better, has, price, steepest, worth } from "./tests";

const and = (o: string[]) => (o.length < 2 ? (o[0] ?? "nothing") : `${o.slice(0, -1).join(", ")} and ${o.at(-1)}`);
const names = (b: number) => and(READINGS.filter((_, i) => has(b, i)).map((r) => r.name));

/** The reader chooses for which readings to say "sick", and hears what the same purse could have bought. */
export default function OwnTest() {
  const [b, put] = useState(0b10010);
  const best = better(b);
  const [p, w, more] = [price(b), worth(b), worth(best)];
  return (
    <>
      <p>For which readings do you say “sick”? Press them to buy them or to give them back.</p>
      <div className="pb-shop" role="group" aria-label="The five readings">
        {READINGS.map((r, i) => (
          <button key={r.name} type="button" aria-pressed={has(b, i)} onClick={() => put(b ^ (1 << i))}>
            <b>{r.name}</b>
            <small>price {r.price}</small>
            <small>worth {r.worth}</small>
          </button>
        ))}
      </div>
      <div className="duo" style={{ marginTop: 22 }}>
        <Pieces
          full={100}
          rows={[
            { name: "size, the price", parts: [0, 0, p], says: `${p}` },
            { name: "power, the worth", parts: [w], says: `${w}` },
            { name: "best without a coin", parts: [0, more], says: `${more}` },
          ]}
        />
        <Say tall={12.2} narrow={15.5}>
          {!b ? (
            <>
              <p className="big">You frighten nobody, and you find nobody.</p>
              <p>The empty test costs nothing and is worth nothing. For the price 0 there is no better one, since every reading costs something.</p>
            </>
          ) : b === 31 ? (
            <>
              <p className="big">You call everybody sick.</p>
              <p>You miss no sick person, and you frighten every healthy one.</p>
            </>
          ) : more > w ? (
            <>
              <p className="big">
                {names(best)} would be worth {more}, for the price {price(best)}.
              </p>
              <p>
                Your {names(b)} {b & (b - 1) ? "cost" : "costs"} {p}, and only {w} of a hundred sick persons are found. Exchange what has a small quotient of worth and price for something with a larger one.
              </p>
            </>
          ) : (
            <>
              <p className="big">
                Without a coin, no test of the size {p} or less has more power.
              </p>
              <p>{steepest(b) ? "You have taken the largest quotients first, without leaving one out. Here a coin would not help either." : "And yet you have left out a reading with a larger quotient than one that you took. With it you would pay more. Only with the help of a coin could the same price buy more."}</p>
            </>
          )}
        </Say>
      </div>
    </>
  );
}
