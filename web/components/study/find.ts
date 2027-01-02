"use client";

import { startTransition, useEffect, useState } from "react";
import type { Found } from "../../lib/search/kinds";

const kept = new Map<string, Found>();
const MOST = 80;

/** What answers to a question while it is being typed. The last answer stays until the next one is there. */
export function useFound(q: string | null, { n = 16, kind = "" }: { n?: number; kind?: string } = {}) {
  const [found, setFound] = useState<({ q: string; kind: string } & Found) | null>(null);
  const [failed, setFailed] = useState(false);
  useEffect(() => {
    if (q === null) return;
    const params = new URLSearchParams({ q: q.trimStart().replace(/\s+/g, " "), n: String(n), ...(kind && { kind }) }).toString();
    // Typing goes before showing what was found.
    const show = (x: Found) => startTransition(() => (setFound({ q, kind, ...x }), setFailed(false)));
    const had = kept.get(params);
    if (had) return show(had);
    const stop = new AbortController();
    const wait = setTimeout(() => {
      fetch(`/api/find?${params}`, { signal: stop.signal })
        .then((r) => (r.ok ? (r.json() as Promise<Found>) : Promise.reject(new Error(String(r.status)))))
        .then((x) => {
          kept.set(params, x);
          if (kept.size > MOST) kept.delete(kept.keys().next().value!);
          show(x);
        })
        .catch(() => stop.signal.aborted || setFailed(true));
    }, 90);
    return () => (clearTimeout(wait), stop.abort());
  }, [q, n, kind]);
  return { found, failed };
}
