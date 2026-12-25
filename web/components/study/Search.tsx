"use client";

import Link from "next/link";
import { useEffect, useRef, useState } from "react";
import type { Place } from "./Finder";

/** Looks through the names in the whole library. The words are kept in the address, so that Back returns to them. */
export function Search() {
  const [q, setQ] = useState<string | null>(null);
  const [found, setFound] = useState<{ q: string; places: Place[] } | null>(null);
  const [failed, setFailed] = useState(false);
  const box = useRef<HTMLInputElement>(null);
  useEffect(() => {
    setQ((location.pathname === "/find" && new URLSearchParams(location.search).get("q")) || "");
    box.current?.focus({ preventScroll: true });
  }, []);
  useEffect(() => {
    if (q === null) return;
    const words = q.trim();
    const stop = new AbortController();
    const wait = setTimeout(() => {
      if (location.pathname === "/find") window.history.replaceState(null, "", words ? `/find?${new URLSearchParams({ q: words })}` : "/find");
      if (!words) return setFound(null);
      fetch(`/api/places?${new URLSearchParams({ q: words, n: "60" })}`, { signal: stop.signal })
        .then((r) => (r.ok ? r.json() : Promise.reject(new Error(String(r.status)))))
        .then((places: Place[]) => (setFound({ q: words, places }), setFailed(false)))
        .catch(() => stop.signal.aborted || setFailed(true));
    }, 160);
    return () => (clearTimeout(wait), stop.abort());
  }, [q]);
  const places = found?.places ?? [];
  return (
    <div className="search">
      <input ref={box} className="input" type="search" value={q ?? ""} placeholder="A theorem, a definition, a reading" aria-label="Words in the name" autoComplete="off" spellCheck={false} onChange={(e) => setQ(e.target.value)} />
      <p className="quiet" role="status">
        {failed ? "The search could not be reached. Try again in a moment." : found && !places.length ? "Nothing by that name." : places.length >= 60 ? "The first sixty. Another word will narrow them." : ""}
      </p>
      {places.length > 0 && (
        <ul className="rows">
          {places.map((p) => (
            <li key={p.href}>
              <Link href={p.href} prefetch={false}>
                {p.title}
              </Link>
              <small>{p.kind}</small>
            </li>
          ))}
        </ul>
      )}
    </div>
  );
}
