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

/** Says when what stands beside it has come alive: until then a press would be lost, so the plate shows that it waits. */
function Alive({ tell }: { tell: (yes: true) => void }) {
  useEffect(() => tell(true), [tell]);
  return null;
}

/** What the reader takes in hand, as wide as the text and its margin. */
function Plate({ name, said, state }: { name: string; said?: string; state: Record<string, unknown> }) {
  const [alive, tell] = useState(false);
  const Hand = hand(name);
  return (
    <div className="plate" data-said={said || undefined} data-study="" data-waits={alive ? undefined : ""}>
      <Suspense>
        <Hand {...state} />
        <Alive tell={tell} />
      </Suspense>
    </div>
  );
}

/** A live object in a reading. What the reader does with it there is not kept. `said`: what its words say of its colours (lib/said.ts). */
export function Live({ name, said, state }: { name: string; said?: string; state: Record<string, unknown> }) {
  if (name.includes("/")) return <Plate name={name} said={said} state={state} />;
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
