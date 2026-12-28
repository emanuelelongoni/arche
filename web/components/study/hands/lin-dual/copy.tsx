"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { whole } from "../lin-shared/parts";
import { copied } from "./copies";
import "./dual.css";

const UNITS = [
  { name: "kilogram", short: "kg", per: 1 },
  { name: "100 grams", short: "× 100 g", per: 10 },
  { name: "gram", short: "g", per: 1000 },
];
const GOODS = ["Flour", "Sugar"];

/** A basket that is copied into a price list, and this once more, with units of the reader's choice. */
export default function Copy() {
  const [kg, fill] = useState([2, 3]);
  const [unit, choose] = useState([0, 0]);
  const c = kg.map((v, i) => copied(v, UNITS[unit[i]].per));
  const factors = unit.map((u) => UNITS[u].per ** 2);
  return (
    <>
      <p>
        In your basket are {GOODS.map((g, i) => (
          <span key={g}>
            {i > 0 && " and "}
            <Scrub value={kg[i]} min={0} max={9} px={18} label={`Kilograms of ${g.toLowerCase()}`} on={(v) => fill(kg.map((o, j) => (j === i ? v : o)))} /> kg of {g.toLowerCase()}
          </span>
        ))}. Choose the units in which you count.
      </p>
      <div className="copies">
        {GOODS.map((g, i) => (
          <section key={g}>
            <p className="big">{g}</p>
            <Choose names={UNITS.map((u) => u.name)} at={unit[i]} on={(u) => choose(unit.map((o, j) => (j === i ? u : o)))} label={`Unit for ${g.toLowerCase()}`} />
            <dl>
              <dt>in the basket</dt>
              <dd>
                {whole(c[i].amount)} {UNITS[unit[i]].short}
              </dd>
              <dt>copied: the price of a {unit[i] === 1 ? "packet of 100 grams" : UNITS[unit[i]].name}</dt>
              <dd>{whole(c[i].amount)}</dd>
              <dt>that is, for a kilogram</dt>
              <dd data-key="">{whole(c[i].perKilo)}</dd>
              <dt>copied once more, into a basket</dt>
              <dd data-key="">
                {whole(c[i].amount)} {UNITS[unit[i]].short}
                {unit[i] > 0 && ` = ${whole(c[i].back)} kg`}
              </dd>
            </dl>
          </section>
        ))}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7em" } as React.CSSProperties}>
        <p className="big">
          {!kg.some(Boolean) ? "An empty basket gives the price list 0 in all units." : factors.every((f) => f === 1) ? "Now count the same basket in other units." : `The price list depends on the units. The basket at the end does not.`}
        </p>
        <p>
          {factors.every((f) => f === 1)
            ? "With kilograms the numbers are copied as they are."
            : `Compared with kilograms, the price is ${factors[0] === factors[1] ? `${whole(factors[0])} times as high for both` : `${factors.map((f, i) => (f === 1 ? `the same for ${GOODS[i].toLowerCase()}` : `${whole(f)} times as high for ${GOODS[i].toLowerCase()}`)).join(" and ")}`}. The second copy undoes this, whatever the units are.`}
        </p>
      </div>
    </>
  );
}
