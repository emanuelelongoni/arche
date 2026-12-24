"use client";
// What the reader writes: kept in this browser until there are accounts. Everything is a record
// with an id that says what it is: "page:/read/…" for what is written on a page, "board:…" for a
// whiteboard, "answer:…" for a solution, "kept:/read/…" for a place kept.
import { useCallback, useEffect, useState } from "react";

/** x, y and pressure. */
export type Pt = [number, number, number];
export type Ink = "ink" | "canopy" | "clay";

/** Where something stands: beside a passage of a page, on a canopy of the tree, or nowhere in particular on a whiteboard. */
interface Placed {
  id: string;
  /** The anchor its coordinates are measured from. */
  at: string;
  /** The first words of that passage, to find or name it when the page has changed. */
  quote?: string;
}
export interface Stroke extends Placed {
  tool: "pen" | "marker";
  ink: Ink;
  size: number;
  pts: Pt[];
}
export interface Hand {
  strokes: Pt[][];
  width: number;
  height: number;
}
export interface Written {
  source: string;
  hand: Hand | null;
}
export type Thing = Placed & { x: number; y: number } & (
    | ({ type: "text" } & Written)
    | { type: "board"; board: string }
    | { type: "link"; href: string; title: string; kind: string }
    | { type: "object"; name: string; state: unknown }
  );

export interface Paper {
  id: string;
  title: string;
  strokes: Stroke[];
  things: Thing[];
  /** For a whiteboard made on another, that one. */
  parent?: string;
  /** For a solution. */
  answer?: Written;
  /** For a place kept: what it is. */
  kind?: string;
  made: number;
  changed: number;
}

export const newId = () => Array.from(crypto.getRandomValues(new Uint8Array(9)), (b) => (b % 36).toString(36)).join("");
export const blank = (id: string, title: string): Paper => ({ id, title, strokes: [], things: [], made: Date.now(), changed: Date.now() });
export const isEmpty = (p: Paper) => !p.strokes.length && !p.things.length && !p.answer?.source.trim() && !p.answer?.hand?.strokes.length;

let opening: Promise<IDBDatabase> | null = null;
const open = () =>
  (opening ??= new Promise((yes, no) => {
    const r = indexedDB.open("arche-study", 1);
    r.onupgradeneeded = () => r.result.createObjectStore("papers", { keyPath: "id" });
    r.onsuccess = () => yes(r.result);
    r.onerror = () => no(r.error);
  }));
async function run<T>(mode: IDBTransactionMode, f: (s: IDBObjectStore) => IDBRequest<T>): Promise<T> {
  const db = await open();
  return new Promise((yes, no) => {
    const r = f(db.transaction("papers", mode).objectStore("papers"));
    r.onsuccess = () => yes(r.result);
    r.onerror = () => no(r.error);
  });
}

const told = new Set<() => void>();
const tell = () => told.forEach((f) => f());
let channel: BroadcastChannel | null = null;
if (typeof BroadcastChannel !== "undefined" && typeof window !== "undefined") {
  channel = new BroadcastChannel("arche-study");
  channel.onmessage = tell;
}
const tellAll = () => (tell(), channel?.postMessage(1));

export const load = (id: string) => run<Paper | undefined>("readonly", (s) => s.get(id));
export const all = () => run<Paper[]>("readonly", (s) => s.getAll());
export async function save(p: Paper) {
  await run("readwrite", (s) => s.put({ ...p, changed: Date.now() }));
  tellAll();
}
export async function remove(id: string) {
  await run("readwrite", (s) => s.delete(id));
  tellAll();
}

/** Everything written, newest first, and again whenever something is saved here or in another window. */
export function useAll(): Paper[] | null {
  const [papers, set] = useState<Paper[] | null>(null);
  useEffect(() => {
    const read = () => void all().then((x) => set(x.sort((a, b) => b.changed - a.changed)));
    read();
    told.add(read);
    return () => void told.delete(read);
  }, []);
  return papers;
}

/** A record in use. Whoever shows it shares it, so that a title and the writing under it are one thing. */
interface Shared {
  now: Paper | null;
  wait: number;
  users: Set<(p: Paper) => void>;
}
const shared = new Map<string, Shared>();
const flush = (s: Shared) => {
  if (!s.wait || !s.now) return;
  clearTimeout(s.wait);
  s.wait = 0;
  void save(s.now);
};
if (typeof window !== "undefined") addEventListener("pagehide", () => shared.forEach(flush));

/** One record, saved a moment after each change, and at once when the page is left. Nothing is saved until something is written. */
export function usePaper(id: string, title: string): [Paper | null, (change: (p: Paper) => Paper) => void] {
  const [paper, set] = useState<Paper | null>(null);
  useEffect(() => {
    let s = shared.get(id);
    if (!s) {
      const made: Shared = { now: null, wait: 0, users: new Set() };
      shared.set(id, (s = made));
      void load(id).then((p) => {
        made.now = p ?? blank(id, title);
        made.users.forEach((f) => f(made.now!));
      });
    }
    const mine = s;
    mine.users.add(set);
    set(mine.now);
    return () => {
      mine.users.delete(set);
      if (mine.users.size) return;
      flush(mine);
      shared.delete(id);
    };
    // The title is only for a record that does not exist yet.
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [id]);
  const change = useCallback(
    (f: (p: Paper) => Paper) => {
      const s = shared.get(id);
      if (!s?.now) return;
      s.now = f(s.now);
      s.users.forEach((u) => u(s.now!));
      clearTimeout(s.wait);
      s.wait = window.setTimeout(() => flush(s), 350);
    },
    [id],
  );
  return [paper, change];
}
