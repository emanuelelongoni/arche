"use client";

import { useEffect, useRef, useState } from "react";

export interface Place {
  href: string;
  title: string;
  kind: string;
}
/** Finds a reading, a theorem or any other place by its name. */
export function Finder({ onPick, onClose }: { onPick: (p: Place) => void; onClose: () => void }) {
  const [q, setQ] = useState("");
  const [found, setFound] = useState<Place[]>([]);
  const box = useRef<HTMLInputElement>(null);
  useEffect(() => box.current?.focus({ preventScroll: true }), []);
  useEffect(() => {
    const stop = new AbortController();
    const wait = setTimeout(() => {
      fetch(`/api/places?${new URLSearchParams({ q })}`, { signal: stop.signal })
        .then((r) => r.json())
        .then(setFound)
        .catch(() => {});
    }, 120);
    return () => (clearTimeout(wait), stop.abort());
  }, [q]);
  return (
    <div className="finder" data-study="" onKeyDown={(e) => e.key === "Escape" && (e.stopPropagation(), onClose())}>
      <input ref={box} type="search" value={q} placeholder="A reading, a theorem, a definition" aria-label="Find a place to link to" onChange={(e) => setQ(e.target.value)} onKeyDown={(e) => e.key === "Enter" && found[0] && onPick(found[0])} />
      <ul>
        {found.map((p) => (
          <li key={p.href}>
            <button type="button" onClick={() => onPick(p)}>
              <span>{p.title}</span>
              <small>{p.kind}</small>
            </button>
          </li>
        ))}
        {q && !found.length && <li className="finder__none">Nothing by that name.</li>}
      </ul>
    </div>
  );
}
