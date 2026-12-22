"use client";

import { OBJECTS } from "./objects";

/** A live object in a reading. What the reader does with it there is not kept. */
export function Live({ name, state }: { name: string; state: Record<string, unknown> }) {
  const o = OBJECTS[name];
  return <div className="live">{o.show({ ...(o.first as object), ...state }, () => {})}</div>;
}
