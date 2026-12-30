"use client";

import { useState, type CSSProperties } from "react";
import { Choose } from "../kit";
import { ideal, inside, isPrime, killers, name, needed, span, type Mono } from "./ideals";
import "./noether.css";

const START: Record<string, Mono[]> = { "xy = 0": [[1, 1]], "x² = xy = 0": [[2, 0], [1, 1]], "x² = y³ = 0": [[2, 0], [0, 3]] };

/** Products of x and y that are 0, a product z that is not, and all that kills z. */
export default function Killers() {
  const [gens, put] = useState<Mono[]>(START["x² = xy = 0"]);
  const [z, setZ] = useState<Mono>([0, 1]);
  const [mode, setMode] = useState(0);
  const names = Object.keys(START);
  const alive = !inside(z, gens);
  const ann = killers(gens, z);
  const long = ann.find((g) => g[0] + g[1] > 1);
  const step: [Mono, Mono] | null = long ? (long[0] ? [[1, 0], [long[0] - 1, long[1]]] : [[0, 1], [0, long[1] - 1]]) : null;
  const change = (g: Mono[]) => put(needed(g));
  const press = (m: Mono) => {
    if (mode) {
      const has = gens.some((g) => g.join() === m.join());
      change(has ? gens.filter((g) => g.join() !== m.join()) : [...gens, m]);
    } else if (!inside(m, gens)) setZ(m);
  };
  const zero = gens.length ? `${gens.map((g) => name(g)).join(" = ")} = 0` : "nothing but 0 is 0";
  return (
    <>
      <Choose names={names} at={names.findIndex((n) => ideal(needed(START[n])) === ideal(gens))} on={(i) => (change(START[names[i]]), setZ([0, 0]))} label="Examples" />
      <div className="duo">
        <div>
          <Choose names={["choose z", "put products to 0"]} at={mode} on={setMode} label="What a press on a product does" />
          <div className="rn-grid" role="group" aria-label="Products of x and y">
            {span(25).map((i) => {
              const m = [i % 5, 4 - Math.floor(i / 5)];
              const dead = inside(m, gens);
              const kills = !dead && alive && inside(m, ann);
              const own = z.join() === m.join();
              return (
                <button key={i} type="button" data-kind={dead ? "dead" : kills ? "kills" : undefined} data-z={own || undefined} disabled={(mode === 1 && i === 20) || (mode === 0 && dead)} onClick={() => press(m)} aria-label={`${name(m)}${dead ? ", is 0" : kills ? ", kills z" : ""}${own ? ", is z" : ""}`}>
                  <i>{name(m)}</i>
                </button>
              );
            })}
          </div>
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "12em" } as CSSProperties}>
          <p>In this ring {zero}.</p>
          {alive ? (
            <>
              <p className="big">
                z = {name(z)} is killed by {ideal(ann)}.
              </p>
              <p>{isPrime(ann) || !step ? "This is a prime ideal." : `This is not a prime ideal. It contains ${name(long!)}, but neither ${name(step[0])} nor ${name(step[1])}. Multiply z by ${name(step[0])}. The result is not 0, and now ${name(step[1])} kills it too.`}</p>
              <p>The shaded products kill z and are not 0 themselves.</p>
            </>
          ) : (
            <p className="big">z = {name(z)} is 0 now. Choose another z.</p>
          )}
        </div>
      </div>
    </>
  );
}
