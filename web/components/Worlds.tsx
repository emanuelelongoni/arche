"use client";

import { useSyncExternalStore } from "react";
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

/* The world a reader has chosen, for each reading: the statement and its proof further down are told in the same one. */
const chosen = new Map<string, number>();
const listeners = new Set<() => void>();
const choose = (of: string, i: number) => {
  chosen.set(of, i);
  listeners.forEach((l) => l());
};
const listen = (l: () => void) => {
  listeners.add(l);
  return () => void listeners.delete(l);
};

/**
 * One statement, or its proof, whose form stays while the words change. All worlds lie on one another and one is seen,
 * so the plate keeps its height, and nothing moves on the page when the other plate follows.
 */
export function Worlds({ of, worlds, proof }: { of: string; worlds: World[]; proof: boolean }) {
  const at = useSyncExternalStore(
    listen,
    () => chosen.get(of) ?? 0,
    () => 0,
  );
  return (
    <div className="plate" data-study="">
      <p className="lab">{proof ? "The same proof, told in" : "The same sentence, said of"}</p>
      <Choose names={worlds.map((x) => x.name)} at={at} on={(i) => choose(of, i)} label="Where it is said" />
      <div className="world" aria-live="polite">
        {worlds.map((w, i) => (
          <div key={w.name} data-off={i !== at || undefined}>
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
        ))}
      </div>
    </div>
  );
}
