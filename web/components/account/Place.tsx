"use client";

import { useEffect, useRef, useState, type ReactNode } from "react";
import { useSync } from "../../lib/account/sync";
import { reader } from "../../lib/study/store";
import { watchProgress } from "../study/useJourney";

/** The reader's own country. It stays empty for somebody who has not begun, and if it cannot be drawn. */
function Country() {
  const host = useRef<HTMLDivElement>(null);
  useEffect(() => {
    let life: AbortController | null = null;
    let away: (() => void) | undefined;
    let wait = 0;
    const draw = async () => {
      life?.abort();
      const mine = (life = new AbortController());
      const { mountYours } = await import("../../app/way/yours");
      if (mine.signal.aborted || !host.current) return;
      away?.();
      away = undefined;
      const made = await mountYours(host.current, mine.signal);
      if (mine.signal.aborted) made?.();
      else away = made;
    };
    const look = () => void draw().catch(() => {});
    look();
    // Several things may arrive at once from another device.
    const off = watchProgress(() => {
      clearTimeout(wait);
      wait = window.setTimeout(look, 400);
    });
    return () => {
      off();
      clearTimeout(wait);
      life?.abort();
      away?.();
    };
  }, []);
  return <div ref={host} />;
}

/** Whoever is signed in sees their country first. For everybody else signing in comes first. */
export function Place({ children }: { children: ReactNode }) {
  const [here, setHere] = useState(false);
  const state = useSync();
  useEffect(() => setHere(true), []);
  const first = here && !!reader && state !== "signin";
  return (
    <>
      {first && <Country key="country" />}
      <div key="account">{children}</div>
      {here && !first && <Country key="country" />}
    </>
  );
}
