"use client";
// The pencil case: one for the whole window, so that a page, a sheet over it and a whiteboard agree.
import { useSyncExternalStore } from "react";
import type { Ink } from "./store";

export type Tool = "pen" | "marker" | "eraser" | "hand" | "text" | "board" | "link" | "object" | "comment";
export interface Case {
  on: boolean;
  tool: Tool;
  ink: Ink;
  /** A pencil has been used, so a finger now only moves the page. */
  pencil: boolean;
  /** What was selected on the page when the case was opened: the highlighter or the comment then takes it. */
  chosen?: Range | null;
}
let now: Case = { on: false, tool: "pen", ink: "ink", pencil: false };
const first = now;
/** The pencil begins in black, and what marks words in green, where black would look like a selection. Each keeps its own ink. */
const inks: { pen: Ink; marker: Ink } = { pen: "ink", marker: "canopy" };
const kindOf = (t: Tool) => (t === "marker" || t === "comment" ? "marker" : "pen");
const told = new Set<() => void>();
export const tools = {
  get: () => now,
  set(change: Partial<Case>) {
    if (change.ink) inks[kindOf(change.tool ?? now.tool)] = change.ink;
    now = { ...now, ...change };
    now.ink = inks[kindOf(now.tool)];
    told.forEach((f) => f());
  },
  watch(f: () => void) {
    told.add(f);
    return () => void told.delete(f);
  },
};
export const useTools = () => useSyncExternalStore(tools.watch, tools.get, () => first);

const PENCIL = "arche-pencil";
/** Whether a pencil was ever used in this browser: then a field for an answer opens as paper. */
export function hasPencil(): boolean {
  try {
    return !!localStorage.getItem(PENCIL);
  } catch {
    return false;
  }
}
/** A pencil has touched the page. */
export function pencilUsed() {
  if (now.pencil) return;
  tools.set({ pencil: true });
  try {
    localStorage.setItem(PENCIL, "1");
  } catch {
    // A private window: the field opens for typing.
  }
}
