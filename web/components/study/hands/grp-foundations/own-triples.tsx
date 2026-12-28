"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { mod, upTo } from "./groups";
import { and } from "./said";
import { powers, said, times, type Triple } from "./triples";

const MODULI = [3, 5, 7, 2];
const zero = (t: Triple) => t.every((x) => !x);

/** Two triples of the reader, their products in both orders, and the powers of the first. */
export default function OwnTriples() {
  const [q, choose] = useState(3);
  const [g, setG] = useState<Triple>([1, 0, 0]);
  const [h, setH] = useState<Triple>([0, 1, 0]);
  const [gh, hg] = [times(q, g, h), times(q, h, g)];
  const all = powers(q, g, q);
  const last = all.at(-1)!;
  const order = powers(q, g, q * q).findIndex(zero) + 1;
  const put = (t: Triple, set: (t: Triple) => void, name: string) => (
    <>
      <i>{name}</i> = (
      {upTo(3).map((i) => (
        <span key={i}>
          <Scrub value={t[i]} min={0} max={q - 1} label={`Entry ${i + 1} of ${name}`} on={(v) => set(t.map((x, j) => (j === i ? v : x)) as Triple)} />
          {i < 2 && ", "}
        </span>
      ))}
      )
    </>
  );
  return (
    <>
      <Choose
        names={MODULI.map((m) => `modulo ${m}`)}
        at={MODULI.indexOf(q)}
        on={(i) => {
          choose(MODULI[i]);
          setG(MODULI[i] === 2 ? [1, 1, 0] : [1, 0, 0]);
          setH([0, 1, 0]);
        }}
        label="The modulus"
      />
      <p>
        Two triples: {put(g, setG, "g")} and {put(h, setH, "h")}.
      </p>
      <div className="duo duo--even">
        <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as React.CSSProperties}>
          <p className="big">{String(gh) === String(hg) ? "gh = hg" : "gh ≠ hg"}</p>
          <p>
            gh = {said(gh)}
            <br />
            hg = {said(hg)}
          </p>
          <p>
            {g[0]} · {h[1]} stands in the third entry of the first, {h[0]} · {g[1]} in that of the second.{" "}
            {String(gh) === String(hg) ? (g[0] * h[1] === h[0] * g[1] ? "These are equal." : `Modulo ${q} these are equal.`) : `Modulo ${q} they differ by ${mod(g[0] * h[1] - h[0] * g[1], q)}.`}
          </p>
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as React.CSSProperties}>
          <p className="big">
            g<sup>{q}</sup> = {zero(last) ? "e" : said(last)}
          </p>
          <p>
            The powers of g are {and(all.map(said))}.
          </p>
          <p>
            {zero(g) ? "g is e itself." : zero(last) ? (q === 2 ? "With other entries this can fail for the modulus 2. Take 1 in the first two." : `So g has order ${q}, and you will find no triple other than e that has another order.`) : `So g has order ${order}. With the even number 2 the products xy do not add up to a multiple of it.`}
          </p>
        </div>
      </div>
    </>
  );
}
