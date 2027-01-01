"use client";

import { useState } from "react";
import { signed } from "../kit";
import { bracket, type Matrix } from "./nilpotent";
import "./nilpotent.css";

const one = (i: number, j: number): Matrix => [0, 1, 2, 3].map((r) => [0, 1, 2, 3].map((s) => +(r === s || (r === i && s === j))));
const START = [one(0, 1), one(1, 2), one(2, 3), one(1, 2)];
const NEXT = [0, 1, 2, -1];
const random = (): Matrix => one(0, 0).map((row, r) => row.map((v, s) => (s > r ? NEXT[Math.floor(Math.random() * 4)] : v)));

function Show({ name, m, on }: { name: string; m: Matrix; on?: (r: number, s: number) => void }) {
  return (
    <figure className="nil__matrix">
      <table aria-label={name}>
        <tbody>
          {m.map((row, r) => (
            <tr key={r}>
              {row.map((v, s) => (
                <td key={s} data-depth={s > r && v ? s - r : undefined} data-quiet={(s <= r && r !== s) || undefined}>
                  {on && s > r ? (
                    <button type="button" aria-label={`${name}, row ${r + 1}, column ${s + 1}`} onClick={() => on(r, s)}>
                      {signed(v)}
                    </button>
                  ) : (
                    signed(v)
                  )}
                </td>
              ))}
            </tr>
          ))}
        </tbody>
      </table>
      <figcaption>{name}</figcaption>
    </figure>
  );
}

/** Four triangular matrices, and their commutators nested in pairs and one by one. */
export default function Depth() {
  const [all, set] = useState(START);
  const [a, b, c, d] = all;
  const change = (k: number) => (r: number, s: number) => set(all.map((m, i) => (i === k ? m.map((row, p) => row.map((v, q) => (p === r && q === s ? NEXT[(NEXT.indexOf(v) + 1) % 4] : v))) : m)));
  const ab = bracket(a, b);
  const cd = bracket(c, d);
  const three = bracket(ab, c);
  return (
    <>
      <p>Click on a number above the diagonal to change it.</p>
      <div className="nil__line">
        {all.map((m, k) => (
          <Show key={k} name={"abcd"[k]} m={m} on={change(k)} />
        ))}
      </div>
      <p className="nil__head">In pairs</p>
      <div className="nil__line">
        <Show name="[a, b]" m={ab} />
        <Show name="[c, d]" m={cd} />
        <Show name="[[a, b], [c, d]]" m={bracket(ab, cd)} />
      </div>
      <p className="nil__head">One by one</p>
      <div className="nil__line">
        <Show name="[a, b]" m={ab} />
        <Show name="[[a, b], c]" m={three} />
        <Show name="[[[a, b], c], d]" m={bracket(three, d)} />
      </div>
      <div className="choose">
        <button type="button" onClick={() => set([random(), random(), random(), random()])}>
          Random numbers
        </button>
        <button type="button" onClick={() => set(START)}>
          Back to the start
        </button>
      </div>
    </>
  );
}
