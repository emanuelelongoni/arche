"use client";

import { Suspense, lazy, useEffect, useState, type ComponentType } from "react";
import { Html } from "../Html";
import { OBJECTS } from "./objects";

type Hand = ComponentType<Record<string, unknown>>;
const loaded = new Map<string, Hand>();
/**
 * What the reader takes in hand under the name `ana-contract/walks`: the default export of hands/ana-contract/walks.tsx.
 * There is no list of them, so that many can be made side by side. Each comes with its own piece of code.
 */
function hand(name: string): Hand {
  if (!loaded.has(name)) loaded.set(name, lazy(() => import(`./hands/${name}.tsx`)));
  return loaded.get(name)!;
}

/** A live object in a reading. What the reader does with it there is not kept. */
export function Live({ name, state }: { name: string; state: Record<string, unknown> }) {
  if (name.includes("/")) {
    const Hand = hand(name);
    return (
      <div className="plate" data-study="">
        <Suspense>
          <Hand {...state} />
        </Suspense>
      </div>
    );
  }
  const o = OBJECTS[name];
  return <div className="live">{o.show({ ...(o.first as object), ...state }, () => {})}</div>;
}

/** Sentences as they are written in the text, until the page has come alive and their numbers can be taken in hand. */
export function LiveText({ name, html }: { name: string; html: string }) {
  const [alive, set] = useState(false);
  useEffect(() => set(true), []);
  const written = <Html className="prose" html={html} />;
  if (!alive) return written;
  const Said = hand(name);
  return (
    <Suspense fallback={written}>
      <div className="prose" data-study="">
        <Said />
      </div>
    </Suspense>
  );
}
