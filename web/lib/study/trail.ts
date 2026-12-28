// The pages read last, and how far. They stay in this browser: whoever only reads makes nothing that an account should hold.
import { drawer, reader, WHO } from "./reader.ts";

export const TRAIL = "arche-trail";
/** Where door.ts keeps what the front page opens with. */
export const DOOR = "arche-door";
/**
 * Whether somebody studies here: they are signed in, they said something about themselves or answered something, or they read
 * three pages. Whoever has not is a visitor, and the front page tells them what this place is. It stands in the page as text
 * too (FIRST_LOOK), so it uses nothing from outside.
 */
export function begun(kept: Pick<Storage, "getItem">, drawer: string): boolean {
  const size = (name: string) => {
    const x = JSON.parse(kept.getItem(name + drawer) ?? "null");
    return Array.isArray(x) ? x.length : Array.isArray(x?.log) ? x.log.length : x ? 1 : 0;
  };
  return !!drawer || size("arche-next") > 0 || size("arche-drills") > 0 || size("arche-trail") > 2;
}
/** Runs before the front page is drawn, so that nobody sees a page they did not ask for. */
export const FIRST_LOOK = `try{var r=JSON.parse(localStorage.getItem(${JSON.stringify(WHO)})||"null"),d=localStorage.getItem(${JSON.stringify(DOOR)}+(r&&r.id?"."+r.id:""));document.documentElement.dataset.door=d||"day";if((${begun.toString()})(localStorage,r&&r.id?"."+r.id:""))document.documentElement.dataset.begun=""}catch(e){}`;
export interface Step {
  href: string;
  title: string;
  at: number;
  /** The part of the page that was before the reader last. */
  part?: { id: string; title: string };
}
const MOST = 12;
export function trail(): Step[] {
  try {
    const t = JSON.parse(localStorage.getItem(drawer(TRAIL, reader)) ?? "[]") as Step[];
    return Array.isArray(t) ? t.filter((s) => typeof s?.href === "string" && s.href.startsWith("/") && !s.href.startsWith("//") && typeof s.title === "string") : [];
  } catch {
    return [];
  }
}
const keep = (t: Step[]) => {
  try {
    localStorage.setItem(drawer(TRAIL, reader), JSON.stringify(t.slice(0, MOST)));
  } catch {}
};
/** Whether a page is one that people read, and so one to come back to. */
export const isRead = (path: string) => /^\/(read|atom)\/|^\/inquiry\/[^/]+\/\d+$/.test(path);

/** Puts the page at the front, and says how to note where on it the reader is. */
export function walked(path: string, title: string): () => void {
  const before = trail().find((s) => s.href === path);
  keep([{ href: path, title, at: Date.now(), part: before?.part }, ...trail().filter((s) => s.href !== path)]);
  let moved = false;
  const onScroll = () => (moved = true);
  const note = () => {
    if (!moved) return;
    moved = false;
    const line = innerHeight * 0.4;
    let part: Step["part"];
    for (const h of document.querySelectorAll<HTMLElement>("main h2[id], main section[id]")) {
      if (h.getBoundingClientRect().top > line) break;
      const name = (h.tagName === "H2" ? h : h.querySelector("h2"))?.textContent?.trim();
      if (name) part = { id: h.id, title: name };
    }
    keep(trail().map((s) => (s.href === path ? { ...s, at: Date.now(), part } : s)));
  };
  const hidden = () => document.visibilityState === "hidden" && note();
  const every = window.setInterval(note, 4000);
  window.addEventListener("scroll", onScroll, { passive: true });
  document.addEventListener("visibilitychange", hidden);
  window.addEventListener("pagehide", note);
  return () => {
    clearInterval(every);
    window.removeEventListener("scroll", onScroll);
    document.removeEventListener("visibilitychange", hidden);
    window.removeEventListener("pagehide", note);
  };
}
