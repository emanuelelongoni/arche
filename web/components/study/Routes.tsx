"use client";

import { createContext, Fragment, useContext, useEffect, useRef, useState, type ReactNode } from "react";
import { onDone } from "../../lib/study/drilled";
import type { Belief } from "../../lib/study/known";
import { answers, arrange, asked, knows, said, type Placing, type Rests } from "../../lib/study/next";
import { reader } from "../../lib/study/reader";

const Fit = createContext<Set<string>>(new Set());

let fetched: Promise<Placing> | null = null;
/** Fetched once, and only for somebody signed in who has answered something. A failure is forgotten. */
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
let latest: { of: string; belief: Belief | null } | null = null;
/** The belief about this reader, worked out again only when they have answered or said something. */
function belief(d: Placing): Belief | null {
  const s = said();
  const log = answers();
  const of = JSON.stringify([s, log.length, log.at(-1)?.at]);
  if (latest?.of !== of) latest = { of, belief: knows(d, log, s, ROUGH) };
  return latest.belief;
}

/**
 * The proofs of a theorem. Somebody who is signed in, and of whom enough is known, gets them in the order in which
 * they can follow them, and those that they seem ready for are marked. Everybody else sees them as they are listed.
 */
export function Routes({ proofs }: { proofs: { id: string; needs: Rests | null; view: ReactNode }[] }) {
  const [own, set] = useState<{ id: string; ready: boolean }[] | null>(null);
  const box = useRef<HTMLDivElement>(null);
  const listed = JSON.stringify(proofs.map(({ id, needs }) => ({ id, needs })));
  useEffect(() => {
    let gone = false;
    const list = JSON.parse(listed) as { id: string; needs: Rests | null }[];
    const look = async () => {
      if (!reader || !list.some((p) => p.needs) || (!answers().length && !asked(said()))) return;
      const d = await placing().catch(() => null);
      // Nothing moves under somebody who reads a proof, or who was sent to one.
      if (!d || gone || box.current?.querySelector("details.route[open]") || list.some((p) => location.hash === `#${p.id}`)) return;
      const b = belief(d);
      set(b && arrange(b, list));
    };
    look();
    const off = onDone(look);
    return () => {
      gone = true;
      off();
    };
  }, [listed]);
  const view = new Map(proofs.map((p) => [p.id, p.view]));
  return (
    <Fit value={new Set(own?.filter((p) => p.ready).map((p) => p.id))}>
      <div className="routes" ref={box}>
        {(own ?? proofs).map(({ id }) => (
          <Fragment key={id}>{view.get(id)}</Fragment>
        ))}
      </div>
    </Fit>
  );
}

export function Ready({ id }: { id: string }) {
  return useContext(Fit).has(id) ? <small className="route__ready">You seem to have what it needs</small> : null;
}
