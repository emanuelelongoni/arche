"use client";

import { useState } from "react";
import { Html } from "./Html";
import { Choose } from "./study/hands/kit";

export interface World {
  name: string;
  /** The statement in the words of this world. What changes from world to world is in bold. */
  says: string;
  so: string;
  /** The steps of the proof, each under the name it has in every world. */
  proof: { name: string; says: string }[];
}

/** One statement, or its proof, whose form stays while the words change. */
export function Worlds({ worlds, proof }: { worlds: World[]; proof: boolean }) {
  const [at, set] = useState(0);
  const w = worlds[at];
  return (
    <div className="plate" data-study="">
      <p className="lab">{proof ? "The same proof, told in" : "The same sentence, said of"}</p>
      <Choose names={worlds.map((x) => x.name)} at={at} on={set} label="Where it is said" />
      <div className="world" aria-live="polite">
        {proof ? (
          <dl>
            {w.proof.map((s) => (
              <div key={s.name}>
                <dt>{s.name}</dt>
                <dd>
                  <Html html={s.says} />
                </dd>
              </div>
            ))}
          </dl>
        ) : (
          <>
            <Html html={w.says} />
            {w.so && <Html className="world__so" html={w.so} />}
          </>
        )}
      </div>
    </div>
  );
}
