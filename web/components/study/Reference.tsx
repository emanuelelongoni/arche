"use client";

import { useCallback, useEffect, useRef, useState, type ReactNode } from "react";
import type { SearchJourney } from "../../app/way/resume";
import { planningRoute, referenceRoute, type Place } from "../../lib/search/kinds";
import { courseFor } from "../../lib/subjectKeys";
import { watchProgress } from "./useJourney";

function indexAt(hash: string) {
  // /library#ana and the original family breadcrumbs open the corresponding shelf.
  const key = hash.slice(1);
  if (key === "techniques") return "theme-techniques";
  const subject = courseFor.get(key);
  return subject ? "themes-" + subject : referenceRoute(hash) || "reference";
}

/** One copy of the index and its progress controls, in the two search
 * contexts and on the Reference page itself. */
export function useReference({ route, browse, standalone = false, fallback }: {
  route?: string;
  browse?: (route: string) => void;
  standalone?: boolean;
  fallback?: ReactNode;
} = {}) {
  const [index, setIndex] = useState("reference");
  const [journey, update] = useState<SearchJourney>();
  const [notice, tell] = useState("");
  const [ready, setReady] = useState(false);
  const [unavailable, failedReference] = useState(false);
  const host = useRef<HTMLDivElement>(null);
  const added = useRef(new Set<string>());
  const refresh = useRef<(included: Set<string>, added: Set<string>) => void>(undefined);
  const currentJourney = useRef<SearchJourney>(undefined);
  const jump = useRef(false);
  const backTo = useRef<number | null>(null);
  const planning = planningRoute(route);
  const at = route?.replace(/^plan-?/, "") || index;
  const move = useCallback((id: string) => {
    jump.current = true;
    if (browse) browse(planning ? "plan-" + id : id);
    else if (standalone) location.hash = id;
    else {
      history.replaceState(history.state, "", "#" + id);
      setIndex(id);
    }
  }, [browse, planning, standalone]);
  const toggle = useCallback(async (place: Place) => {
    const { href, title } = place;
    try {
      const saved = currentJourney.current ?? await (await import("../../app/way/resume")).searchJourney();
      const remove = added.current.has(href);
      if (!saved.canAdd(place) || (saved.included.has(href) && !remove)) return;
      saved.toggle(place, remove);
      if (planning) {
        location.hash = "journey";
        return;
      }
      if (remove) added.current.delete(href);
      else added.current.add(href);
      tell(remove ? "Removed from your journey." : "Added to your journey.");
    } catch {
      tell(`Could not add “${title}”. Try again.`);
    }
  }, [planning]);

  useEffect(() => {
    let run = 0;
    const load = async () => {
      const here = ++run;
      try {
        const { searchJourney } = await import("../../app/way/resume");
        const state = await searchJourney();
        if (here !== run) return;
        currentJourney.current = state;
        update(state);
        refresh.current?.(state.included, added.current);
      } catch {
        // Direct links still work when the journey catalogue is offline.
      }
    };
    void load();
    const off = watchProgress(load);
    return () => { run++; off(); };
  }, []);
  useEffect(() => {
    if (route) return;
    const change = () => setIndex(indexAt(location.hash));
    change();
    window.addEventListener("hashchange", change);
    return () => window.removeEventListener("hashchange", change);
  }, [route]);
  useEffect(() => {
    const controller = new AbortController();
    const { signal } = controller;
    const node = host.current!;
    void (async () => {
      const { reference } = await import("../../app/way/reference.js");
      const sync = await reference(node, at, signal, move, toggle, planning);
      if (signal.aborted) return;
      if (sync && standalone) setReady(true);
      refresh.current = sync;
      sync?.(currentJourney.current?.included ?? new Set(), added.current);
      if (jump.current) {
        node.scrollIntoView({ block: "start" });
        node.focus({ preventScroll: true });
        jump.current = false;
      } else if (backTo.current !== null) {
        const dialog = node.closest(".going");
        if (dialog && !dialog.querySelector("input")?.value) {
          dialog.scrollTop = backTo.current;
          backTo.current = null;
        }
      }
    })().catch(() => { if (!signal.aborted) failedReference(true); });
    return () => { controller.abort(); refresh.current = undefined; };
  }, [at, move, planning, standalone, toggle]);
  // On /library the server index remains usable if the catalogue cannot load.
  // Remove it once the interactive index has attached its shadow root.
  const reference = (
    <div ref={host} className="search__reference" tabIndex={-1}>
      {standalone ? (ready ? null : fallback) : unavailable ? <p>Reference is unavailable. <a href="/find">Search the library</a></p> : "Loading Reference…"}
    </div>
  );
  return { reference, host, backTo, journey, added, toggle, planning, notice, tell, unavailable };
}

export function LibraryReference({ children }: { children: ReactNode }) {
  const { reference, notice } = useReference({ standalone: true, fallback: children });
  return (
    <>
      <p className="sr" role="status">{notice}</p>
      {reference}
    </>
  );
}
