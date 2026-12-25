"use client";

import { createContext, Fragment, useContext, useEffect, useRef, useState, type ReactNode } from "react";
import { onDone } from "../../lib/study/drilled";
import type { Belief } from "../../lib/study/known";
import { answers, beliefOf, hasAll, said, type Placing } from "../../lib/study/next";

const Fit = createContext<Set<string>>(new Set());

let fetched: Promise<Placing> | null = null;
/** Fetched once, and only for somebody who has told `/next` something. A failure is forgotten. */
const placing = () => {
  fetched ??= fetch("/next/known").then((x) => {
    if (!x.ok) throw new Error(`${x.status}`);
    return x.json() as Promise<Placing>;
  });
  fetched.catch(() => (fetched = null));
  return fetched;
};

/** Fewer sets than `/next` draws: here nothing is to be read before this is worked out, and a rough answer will do. */
const ROUGH = 300;
let latest: { of: string; belief: Belief } | null = null;
/** The belief about this reader, worked out again only when they have answered or said something. */
function belief(d: Placing): Belief {
  const s = said();
  const log = answers();
  const of = JSON.stringify([s, log.length, log.at(-1)?.at]);
  if (latest?.of !== of) latest = { of, belief: beliefOf(d, log, s, ROUGH) };
  return latest.belief;
}

/**
 * The proofs of a theorem. Those that this reader seems ready for are marked and come first; the others keep their
 * order. Whoever has not been at `/next` sees them as they are listed.
 */
export function Routes({ proofs }: { proofs: { id: string; /** Places of the readings it needs, or null if that is not known. */ needs: number[] | null; view: ReactNode }[] }) {
  const [fit, set] = useState<Set<string>>(new Set());
  const box = useRef<HTMLDivElement>(null);
  const placed = JSON.stringify(proofs.map((p) => [p.id, p.needs]));
  useEffect(() => {
    let gone = false;
    const list = JSON.parse(placed) as [string, number[] | null][];
    const look = async () => {
      if (said().from === null || !list.some(([, needs]) => needs)) return set(new Set());
      const d = await placing().catch(() => null);
      // Nothing moves under somebody who reads a proof, or who was sent to one.
      if (!d || gone || box.current?.querySelector("details.route[open]") || list.some(([id]) => location.hash === `#${id}`)) return;
      const b = belief(d);
      set(new Set(list.flatMap(([id, needs]) => (needs && hasAll(b, needs) ? [id] : []))));
    };
    look();
    const off = onDone(look);
    return () => {
      gone = true;
      off();
    };
  }, [placed]);
  return (
    <Fit value={fit}>
      <div className="routes" ref={box}>
        {[...proofs.filter((p) => fit.has(p.id)), ...proofs.filter((p) => !fit.has(p.id))].map((p) => (
          <Fragment key={p.id}>{p.view}</Fragment>
        ))}
      </div>
    </Fit>
  );
}

export function Ready({ id }: { id: string }) {
  return useContext(Fit).has(id) ? <small className="route__ready">You seem to have what it needs</small> : null;
}
