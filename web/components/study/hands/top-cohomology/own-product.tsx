"use client";

import { useState } from "react";
import { Scrub, signed } from "../kit";
import { corners, onTyre, town, type Place } from "../top-simplicial/net";
import { FIELDS, PLACES, Tyre, onMap, press, shape, spot } from "../top-simplicial/tyre";
import { changed, product, total } from "./table";
import "./own-table.css";

const STILL = [0, 0, 0, 0, 0, 0, 0];
const START = 1;
const middle = (places: Place[]) => [0, 1].map((k) => places.reduce((s, p) => s + spot(p)[k], 0) / 3);

/** The product of the reader's own two tables on the unrolled tyre, a number in each field, and its total over the tyre. */
export default function OwnProduct() {
  const [t, set] = useState({ p: 1, q: 0, r: 0, s: 1, clocks: STILL });
  const f = { x: t.p, y: t.q, clocks: t.clocks };
  const g = { x: t.r, y: t.s, clocks: STILL };
  const values = product(f, g);
  const all = total(values);
  const area = t.p * t.s - t.q * t.r;
  const wound = changed(f) > 0;
  const zeroes = !(t.p || t.q) || !(t.r || t.s);
  const wind = (i: number) => set({ ...t, clocks: t.clocks.map((c, j) => (j === i ? (c + 1) % 4 : c)) });
  const part = (key: "p" | "q" | "r" | "s", label: string) => <Scrub value={t[key]} min={-3} max={3} label={label} on={(v) => set({ ...t, [key]: v })} />;
  return (
    <>
      <p>
        Multiply two tables of your own,{" "}
        <span style={{ whiteSpace: "nowrap" }}>
          a = {part("p", "How often f is taken in a")} · <i>f</i> + {part("q", "How often g is taken in a")} · <i>g</i>
        </span>{" "}
        and{" "}
        <span style={{ whiteSpace: "nowrap" }}>
          b = {part("r", "How often f is taken in b")} · <i>f</i> + {part("s", "How often g is taken in b")} · <i>g</i>
        </span>
        . Each field shows its value of a ∪ b. Touch a town to put its clock forward. The differences of the clocks are added to a.
      </p>
      <div className="duo">
        <Tyre
          start={START}
          label="The unrolled tyre with the value of the product in each field."
          land={FIELDS.map((c) => {
            const v = values[onTyre(START, c)] * (c[2] ? -1 : 1);
            return v ? <path key={c.join()} className={v > 0 ? "more" : "less"} d={shape(c)} /> : null;
          })}
        >
          {FIELDS.filter((c) => corners(c).every(onMap)).map((c) => {
            const [x, y] = middle(corners(c));
            return (
              <text key={c.join()} className="value" x={x} y={y + 6}>
                {signed(values[onTyre(START, c)])}
              </text>
            );
          })}
          {PLACES.map((p) => {
            const i = town(START, p);
            const [x, y] = spot(p);
            return (
              <g key={p.join()} {...press(() => wind(i))} aria-label={`Town ${i}. Its clock shows ${t.clocks[i]}. Put it forward.`}>
                <circle className="place" data-wound={t.clocks[i] > 0 || undefined} cx={x} cy={y} r={12} />
                <text x={x} y={y + 5} style={{ fontSize: 15 }}>
                  {i}
                </text>
                <circle className="touch" cx={x} cy={y} r={20} />
              </g>
            );
          })}
        </Tyre>
        <div>
          <div className="duo__say" aria-live="polite" style={{ "--say": "17em" } as React.CSSProperties}>
            <p className="lab">Green fields count as plus, the others as minus. A field with its point down has the sign turned.</p>
            <p className="big">The total over the tyre is {signed(all)}.</p>
            <p>
              This is 7 times {signed(t.p)} · {t.s < 0 ? `(${signed(t.s)})` : t.s} − {t.q < 0 ? `(${signed(t.q)})` : t.q} · {t.r < 0 ? `(${signed(t.r)})` : t.r} = {signed(area)}, the area with a sign that ({signed(t.p)}, {signed(t.q)}) and ({signed(t.r)}, {signed(t.s)}) span.
            </p>
            <p>
              {wound
                ? "Your clocks have changed the table a, and the numbers in the fields with it, but not the total."
                : zeroes
                  ? "One of the two tables is zero, so there is nothing to multiply."
                  : area
                    ? "So neither of the two tables is a multiple of the other, not even up to clocks."
                    : "One table is a multiple of the other. A width and a height along the same direction span no area."}
            </p>
          </div>
          <p className="hands__acts">
            <button type="button" className="drill__link" onClick={() => set({ ...t, p: t.r, q: t.s, r: t.p, s: t.q, clocks: STILL })}>
              Exchange a and b
            </button>
            <button type="button" className="drill__link" disabled={!t.clocks.some((c) => c)} onClick={() => set({ ...t, clocks: STILL })}>
              All clocks to 0
            </button>
          </p>
        </div>
      </div>
    </>
  );
}
