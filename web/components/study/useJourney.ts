"use client";

import { useEffect, useState, useSyncExternalStore } from "react";
import type { SavedPlan } from "../../app/way/resume";
import { onDone } from "../../lib/study/drilled";
import { said } from "../../lib/study/next";

export function watchProgress(refresh: () => void) {
  const off = onDone(refresh);
  window.addEventListener("pageshow", refresh);
  window.addEventListener("hashchange", refresh);
  window.addEventListener("arche-done-kept", refresh);
  return () => {
    off();
    window.removeEventListener("pageshow", refresh);
    window.removeEventListener("hashchange", refresh);
    window.removeEventListener("arche-done-kept", refresh);
  };
}

export function useHasGoal() {
  return useSyncExternalStore(watchProgress, () => !!said().goal, () => false);
}

// /next also has older goals with their own placement questions. Leave those
// with /next unless the reader has chosen a journey in the planner.
export function useJourney(path?: string, onlySaved = false) {
  const [value, set] = useState<SavedPlan | "loading" | "unavailable" | null>("loading");
  useEffect(() => {
    let version = 0;
    const refresh = async () => {
      const run = ++version;
      const s = said();
      if (!s.goal || (onlySaved && s.journey !== s.goal)) return set(null);
      try {
        const { resume } = await import("../../app/way/resume");
        const saved = await resume(path);
        if (run === version) set(saved); // Null: this build knows none of the saved goals. They are kept, and the page is as without a journey.
      } catch {
        if (run === version) set("unavailable");
      }
    };
    void refresh();
    const off = watchProgress(refresh);
    return () => {
      version++;
      off();
    };
  }, [path, onlySaved]);
  return value;
}
