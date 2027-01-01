"use client";
// What the reader writes. It is kept in this browser first, so that writing never waits for a
// connection; for someone signed in, lib/account/sync.ts then keeps it the same in their account.
// Everything is a record with an id that says what it is: "page:/read/…" for what is written on a
// page, "board:…" for a whiteboard, "answer:<id of the question>" for an answer, "kept:/read/…" for
// a place kept, "done:…" for what was answered to exercises (done.ts).
import { begin, count, failure } from "../diagnostics/probe";
import { DONE, joinDone, type Done } from "./done";
import { arrived, drilled, forget as forgetDone, onKept, saidAt } from "./drilled";
import { drawer, reader, WHO, type Reader } from "./reader";
import { useCallback, useEffect, useRef, useState } from "react";
import { isWorth, join, merge, reuse, sameWork, upgrade, VERSION } from "./backup";
import type { Reply, Sent } from "../account/papers";
import type { Anchor } from "../anchor";
/** x, y and pressure. */
export type Pt = [number, number, number];
export type Ink = "ink" | "canopy" | "clay";

/** Where something stands: beside a passage of a page, on an inquiry of the crown, or nowhere in particular on a whiteboard. */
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
  /** What a model read in it. The strokes are the original; this can always be made again. */
  read?: Read;
}
/** A line of handwriting in words. */
export interface ReadLine {
  /** The names of its strokes (lib/handwriting/lines.ts). */
  ink: string[];
  /** Words with LaTeX between dollar signs, as the reader left them. */
  text: string;
  /** As the model gave them, so that its mistakes can be counted. */
  said: string;
  unsure: boolean;
  /** Another way to read it, or nothing. */
  other: string;
}
export interface Read {
  lines: ReadLine[];
  /** The reader has said that this is what they wrote. */
  checked: boolean;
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
    // A highlight, a comment, or both. With an anchor it belongs to those words and stands wherever they do; without
    // one it stands where it was put. Nobody but the reader ever gets it, their assistant included.
    | ({ type: "mark"; ink: Ink; anchor?: Anchor } & Written)
  );
export type Mark = Extract<Thing, { type: "mark" }>;

/** What an answer was written for. */
export interface Ask {
  /** The page it was asked on. */
  page: string;
  size: "line" | "short" | "proof";
  /** The question in words, where it was made on the spot and cannot be found by its id. */
  question?: string;
}

export interface Paper {
  /** The version of its form; see backup.ts. */
  v?: number;
  id: string;
  title: string;
  strokes: Stroke[];
  things: Thing[];
  /** For a whiteboard made on another, that one. */
  parent?: string;
  /** For an answer: what was written, and for what. */
  answer?: Written;
  ask?: Ask;
  /** For a place kept: what it is. */
  kind?: string;
  made: number;
  changed: number;
}

export const newId = () => Array.from(crypto.getRandomValues(new Uint8Array(9)), (b) => (b % 36).toString(36)).join("");
export const blank = (id: string, title: string): Paper => ({ v: VERSION, id, title, strokes: [], things: [], made: Date.now(), changed: Date.now() });
export { isEmpty } from "./backup";

// ── Whose work it is ──────────────────────────────────────────────────────────────────────────

export { reader, type Reader } from "./reader";
const NOBODY = "arche-study";
const nameFor = (r: Reader | null) => drawer(NOBODY, r);

// ── The database of the browser ───────────────────────────────────────────────────────────────

/**
 * Each account has a database of its own, so that two people at one computer never mix, and what is
 * written by nobody in particular has another. An account's has two more stores: "todo", the ids
 * changed here and not yet sent, and "synced", each record as the account last had it, with its
 * version. Under the id "" that store keeps how far this browser has read.
 */
const connect = (name: string, kept: boolean) =>
  new Promise<IDBDatabase>((yes, no) => {
    const r = indexedDB.open(name, 1);
    r.onupgradeneeded = () => {
      r.result.createObjectStore("papers", { keyPath: "id" });
      if (kept) for (const s of ["todo", "synced"]) r.result.createObjectStore(s, { keyPath: "id" });
    };
    r.onsuccess = () => {
      r.result.onversionchange = () => r.result.close();
      yes(r.result);
    };
    r.onerror = () => no(r.error);
  }).then((db) => found(db, name, kept));
let opened: IDBDatabase | null = null;
let opening: Promise<IDBDatabase> | null = null;
const open = () => (opening ??= connect(nameFor(reader), !!reader).then((db) => (opened = db)));
const ask = <T>(r: IDBRequest<T>) => new Promise<T>((yes, no) => ((r.onsuccess = () => yes(r.result)), (r.onerror = () => no(r.error))));
const STORES = reader ? ["papers", "todo", "synced"] : ["papers"];

/** All of it is done or none. */
async function work<T>(f: (t: IDBTransaction) => Promise<T>, db?: IDBDatabase): Promise<T> {
  const t = (db ?? (await open())).transaction(db ? ["papers"] : STORES, "readwrite");
  const done = new Promise<void>((yes, no) => {
    t.oncomplete = () => yes();
    t.onabort = () => no(t.error);
  });
  // Seen below; without this a failure inside f would be reported twice.
  done.catch(() => {});
  let out: T;
  try {
    out = await f(t);
  } catch (e) {
    try {
      t.abort();
    } catch {}
    throw e;
  }
  await done;
  return out;
}
/** Observe the original transaction promise. A successful put alone does not mean a commit. */
function saving<T>(write: (t: IDBTransaction) => Promise<T>) {
  const end = begin("save");
  const committed = work(write);
  if (end) void committed.then(() => end("ok"), (e) => end(failure(e)));
  return committed;
}

/** The ids given have changed here, and the account has to hear of it. */
const owe = (t: IDBTransaction, ...ids: string[]) => {
  if (reader) for (const id of ids) t.objectStore("todo").put({ id });
};
const put = (t: IDBTransaction, ...papers: Paper[]) => {
  for (const p of papers) t.objectStore("papers").put(p);
  owe(t, ...papers.map((p) => p.id));
};

// ── What was written just before a page went ───────────────────────────────────────────────────

/**
 * A browser may end a page before the database has stored what was asked of it last. So what is
 * written and not yet known to be stored is also laid in localStorage as the page goes, which is
 * done at once, and taken up when the database is next opened.
 */
interface Left {
  paper: Paper;
  /** When the forms it was written on were changed. Any other form in the database is someone else's. */
  on: (number | undefined)[];
}
const leftAt = (name: string, id = "") => `${name}:left:${id}`;
const leftIn = (name: string) => Object.keys(localStorage).filter((k) => k.startsWith(leftAt(name)));
function lay(paper: Paper, on: Left["on"]) {
  try {
    localStorage.setItem(leftAt(nameFor(reader), paper.id), JSON.stringify({ paper, on } satisfies Left));
  } catch {
    // No room, or not allowed: the database alone has to do.
  }
}
/** That record is stored now, or a later form of it. */
function unlay(paper: Paper) {
  try {
    const key = leftAt(nameFor(reader), paper.id);
    const left = JSON.parse(localStorage.getItem(key) ?? "null") as Left | null;
    if (left && left.paper.changed <= paper.changed) localStorage.removeItem(key);
  } catch {}
}
function forgetLeft(r: Reader | null) {
  try {
    for (const key of leftIn(nameFor(r))) localStorage.removeItem(key);
  } catch {}
}
/** Puts what was laid aside into the database, and only then takes it away. */
async function found(db: IDBDatabase, name: string, kept: boolean): Promise<IDBDatabase> {
  try {
    for (const key of leftIn(name)) {
      const text = localStorage.getItem(key);
      if (!text) continue;
      const { paper, on } = JSON.parse(text) as Left;
      const mine = upgrade(paper);
      const t = db.transaction(kept ? ["papers", "todo"] : ["papers"], "readwrite");
      const done = new Promise<void>((yes, no) => ((t.oncomplete = () => yes()), (t.onabort = () => no(t.error))));
      done.catch(() => {});
      const there = await ask<Paper | undefined>(t.objectStore("papers").get(mine.id));
      if (there?.changed !== mine.changed) {
        const all = !there || on.includes(there.changed) ? [mine] : merge(undefined, mine, upgrade(there));
        // Another form than either, so that every window sees that it has changed.
        if (all[0] !== mine) all[0] = { ...all[0], changed: Date.now() };
        for (const p of all) {
          t.objectStore("papers").put(p);
          if (kept) t.objectStore("todo").put({ id: p.id });
        }
      }
      await done;
      if (localStorage.getItem(key) === text) localStorage.removeItem(key);
      count("recovery", "ok");
    }
  } catch {
    count("recovery", "failed");
    // It stays where it is, for the next time.
  }
  return db;
}

// ── Telling whoever shows it ──────────────────────────────────────────────────────────────────

const told = new Set<() => void>();
const tell = () => told.forEach((f) => f());
let channel: BroadcastChannel | null = null;
if (typeof BroadcastChannel !== "undefined" && typeof window !== "undefined") {
  channel = new BroadcastChannel("arche-study");
  channel.onmessage = (e) => (e.data === "reader" ? location.reload() : (refresh(), tell()));
}
const tellAll = () => (tell(), channel?.postMessage(1));
let wanted = () => {};
/** Calls f whenever something here has to be sent to the account. */
export const onOwed = (f: () => void) => void (wanted = f);

// ── Reading and writing ───────────────────────────────────────────────────────────────────────

const read = async () => (await open()).transaction("papers").objectStore("papers");
export const load = async (id: string) => {
  const end = begin("load");
  try {
    const p = await ask<Paper | undefined>((await read()).get(id));
    const paper = p && upgrade(p);
    end?.("ok");
    return paper;
  } catch (e) {
    end?.(failure(e));
    throw e;
  }
};
export const all = async () => (await ask<Paper[]>((await read()).getAll())).map(upgrade);
const stamped = (p: Paper): Paper => ({ ...p, v: VERSION, changed: Date.now() });
const saved = () => (tellAll(), lasting(), wanted());
export async function save(p: Paper) {
  await saving(async (t) => put(t, stamped(p)));
  saved();
}
let asked = false;
/** Asks the browser, once, not to clear this away by itself when it is short of space. It may refuse. */
function lasting() {
  if (asked) return;
  asked = true;
  void navigator.storage?.persist?.().catch(() => {});
}
/** Brings back a copy, all of it or none, and says how many records it changed. */
export async function restore(copy: Paper[]): Promise<number> {
  const n = await saving(async (t) => {
    const back = join((await ask<Paper[]>(t.objectStore("papers").getAll())).map(upgrade), copy);
    put(t, ...back);
    return back.length;
  });
  if (n) refresh();
  saved();
  return n;
}
export async function remove(id: string) {
  await saving(async (t) => {
    t.objectStore("papers").delete(id);
    owe(t, id);
  });
  tellAll();
  wanted();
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

/** Whether something is kept, without reading all that is written. Null until it is known. */
export function useHas(id: string): boolean | null {
  const [has, set] = useState<boolean | null>(null);
  useEffect(() => {
    let live = true;
    const look = () => void read().then((s) => ask(s.count(id))).then((n) => live && set(n > 0));
    set(null);
    look();
    told.add(look);
    return () => void ((live = false), told.delete(look));
  }, [id]);
  return has;
}

// ── A record in use ───────────────────────────────────────────────────────────────────────────

/** Whoever shows a record shares it, so that a title and the writing under it are one thing. */
interface Shared {
  now: Paper | null;
  /** As it was last read or stored: what has changed since then was written here. */
  last: Paper | undefined;
  wait: number;
  users: Set<(p: Paper) => void>;
  /** Those who have to know what came from elsewhere: the record before and after it. */
  outside: Set<Outside>;
}
type Outside = (before: Paper, after: Paper) => void;
const shared = new Map<string, Shared>();
/** On their way into the database, by id: each with the time of the form it was written on. */
const going = new Map<string, { paper: Paper; on: number | undefined }>();
const show = (s: Shared, p: Paper) => ((s.now = p), s.users.forEach((f) => f(p)));

/** Shows what came from another window or another device. */
function arrive(s: Shared, p: Paper) {
  const before = s.now!;
  const after = reuse(before, p);
  s.outside.forEach((f) => f(before, after));
  show(s, after);
}

/** Stores what was written here. If the record has changed underneath, by another window or another device, both are kept. */
async function flush(s: Shared) {
  if (!s.wait || !s.now) return;
  clearTimeout(s.wait);
  s.wait = 0;
  const mine = s.now;
  const { last } = s;
  // Set at once: the next change may be stored before this one is done.
  const next = (s.last = s.now = stamped(mine));
  going.set(next.id, { paper: next, on: last?.changed });
  const [out, ...others] = await saving(async (t) => {
    const there = await ask<Paper | undefined>(t.objectStore("papers").get(mine.id));
    const all = there && there.changed !== last?.changed ? merge(last, next, upgrade(there)) : ([next] as const);
    const done = [all[0] === next ? next : stamped(all[0]), ...all.slice(1)];
    put(t, ...done);
    return done;
  });
  if (going.get(next.id)?.paper === next) going.delete(next.id);
  unlay(next);
  // Whatever was stored after this has found the other's writing there and put it together itself.
  if (out !== next && s.last === next) {
    s.last = out;
    arrive(s, s.now === next ? out : merge(next, { ...s.now, changed: Date.now() }, out)[0]);
  }
  if (others.length || out !== next) refresh();
  saved();
}
/** As the page goes, nothing that waits for a promise is done any more: all is asked for at once, and laid aside until it is stored. */
const leave = () => {
  going.forEach(({ paper, on }) => lay(paper, [on]));
  shared.forEach((s) => {
    if (!s.wait || !s.now) return;
    const on = [s.last?.changed, ...(going.has(s.now.id) ? [going.get(s.now.id)!.on] : [])];
    clearTimeout(s.wait);
    s.wait = 0;
    const p = (s.last = s.now = stamped(s.now));
    lay(p, on);
    // Not open yet: it is stored from where it was laid.
    if (!opened) return;
    const t = opened.transaction(STORES, "readwrite");
    put(t, p);
    t.oncomplete = () => (unlay(p), tellAll(), wanted());
    t.commit();
  });
};
/** A record in use here may have been written on in another window or on another device. */
function refresh() {
  void joinUp();
  shared.forEach((s, id) => {
    void load(id).then((p) => {
      if (!p || !s.now || p.changed === s.last?.changed) return;
      const next = s.wait ? merge(s.last, { ...s.now, changed: Date.now() }, p)[0] : p;
      s.last = p;
      arrive(s, next);
    });
  });
}
if (typeof window !== "undefined") {
  addEventListener("pagehide", leave);
  // An iPad may end a page in the background without telling it.
  document.addEventListener("visibilitychange", () => document.visibilityState === "hidden" && leave());
}

/** One record, saved a moment after each change, and at once when the page is left. Nothing is saved until something is written. */
export function usePaper(id: string, title: string, outside?: Outside): [Paper | null, (change: (p: Paper) => Paper) => void] {
  const [paper, set] = useState<Paper | null>(null);
  const heard = useRef(outside);
  heard.current = outside;
  useEffect(() => {
    let s = shared.get(id);
    if (!s) {
      const made: Shared = { now: null, last: undefined, wait: 0, users: new Set(), outside: new Set() };
      shared.set(id, (s = made));
      void load(id).then((p) => {
        made.last = p;
        show(made, p ?? blank(id, title));
      });
    }
    const mine = s;
    const hear: Outside = (a, b) => heard.current?.(a, b);
    mine.users.add(set);
    mine.outside.add(hear);
    set(mine.now);
    return () => {
      mine.users.delete(set);
      mine.outside.delete(hear);
      if (mine.users.size) return;
      void flush(mine);
      shared.delete(id);
    };
    // The title is only for a record that does not exist yet.
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [id]);
  const change = useCallback(
    (f: (p: Paper) => Paper) => {
      const s = shared.get(id);
      if (!s?.now) return;
      show(s, f(s.now));
      clearTimeout(s.wait);
      s.wait = window.setTimeout(() => void flush(s), 350);
    },
    [id],
  );
  return [paper, change];
}

// ── What was answered ─────────────────────────────────────────────────────────────────────────

function atHand(r: Reader | null): Done {
  let said: Done["said"] = null;
  try {
    said = JSON.parse(localStorage.getItem(saidAt(r)) ?? "null") as Done["said"];
  } catch {
    // Unreadable: as if nothing had been said.
  }
  return { kept: drilled(r), said: said?.v === 1 ? said : null };
}
const doneIn = async (t: IDBTransaction) => (await ask<Paper[]>(t.objectStore("papers").getAll(IDBKeyRange.bound(DONE, `${DONE}\uffff`)))).map(upgrade);

let joining: Promise<void> | null = null;
let onceMore = false;
/** Joins what is at hand in localStorage and the records of it, both ways. */
function joinUp(): Promise<void> {
  if (joining) return (onceMore = true), joining;
  return (joining = (async () => {
    try {
      do {
        onceMore = false;
        const stored = await work(async (t) => {
          const papers = await doneIn(t);
          // Read only now, so that nothing answered or taken away meanwhile is missed.
          const { kept, said, store } = joinDone(atHand(reader), papers, VERSION);
          arrived(kept, said);
          put(t, ...store);
          return store.length;
        });
        if (stored) (tellAll(), wanted());
      } while (onceMore);
    } catch {
      // A private window without a database: what is at hand serves alone.
    } finally {
      joining = null;
    }
  })());
}
if (typeof window !== "undefined") {
  onKept(() => void joinUp());
  void joinUp();
}

// ── The account's side; only lib/account/sync.ts calls these ──────────────────────────────────

interface Synced {
  id: string;
  version: number;
  paper?: Paper | null;
  /** Only under the id "": which life of the account this browser has read. */
  life?: number;
}
/** As many characters as go into one request. They shrink to about a third on the way. */
const LOAD = 6_000_000;

/** What has to be sent next, and how far this browser has read. Leaves out the ids given. */
export const owed = (without: Set<string>): Promise<{ since: number; life: number; send: Sent[] }> =>
  work(async (t) => {
    const synced = t.objectStore("synced");
    const { version: since = 0, life = 0 } = (await ask<Synced | undefined>(synced.get(""))) ?? {};
    const send: Sent[] = [];
    let size = 0;
    const pending = (await ask(t.objectStore("todo").getAllKeys())) as string[];
    count("pending", "ok", undefined, pending.length);
    for (const id of pending) {
      if (without.has(id)) continue;
      const p = await ask<Paper | undefined>(t.objectStore("papers").get(id));
      const was = await ask<Synced | undefined>(synced.get(id));
      if (!was?.paper && (!p || !isWorth(p))) {
        t.objectStore("todo").delete(id);
        continue;
      }
      size += p ? JSON.stringify(p).length : 0;
      if (send.length && (size > LOAD || send.length === 200)) break;
      send.push({ id, version: was?.version ?? 0, paper: p ? upgrade(p) : null });
    }
    return { since, life, send };
  });

/** Takes in what the account answered. What was written here in the meantime is never lost to it. */
export async function settle(sent: Sent[], reply: Reply): Promise<void> {
  const changed = await work(async (t) => {
    const [papers, todo, synced] = STORES.map((s) => t.objectStore(s));
    const here = async (id: string) => {
      const p = await ask<Paper | undefined>(papers.get(id));
      return p && upgrade(p);
    };
    for (const { id, version } of reply.taken) {
      const { paper } = sent.find((x) => x.id === id)!;
      synced.put({ id, version, paper });
      const now = await here(id);
      if (paper ? now && sameWork(now, paper) : !now) todo.delete(id);
    }
    let changed = false;
    for (const { id, version, paper: got } of reply.papers) {
      const was = await ask<Synced | undefined>(synced.get(id));
      if (was && was.version >= version) continue;
      // It may have been kept by an earlier version of the site.
      if (was?.paper) was.paper = upgrade(was.paper);
      const paper = got && upgrade(got);
      const now = await here(id);
      const mine = !!(await ask(todo.get(id)));
      synced.put({ id, version, paper });
      if (!mine || (paper && now && sameWork(now, paper))) {
        if (paper) papers.put(paper);
        else {
          papers.delete(id);
          // Only emptying the account takes these away; what is at hand must not bring them back.
          if (id.startsWith(DONE)) forgetDone(reader);
        }
        todo.delete(id);
        changed ||= !now || !paper || now.changed !== paper.changed;
      } else if (!now) {
        // Thrown away here. If it was written on elsewhere since, it comes back.
        if (!paper) todo.delete(id);
        else if (!was?.paper || !sameWork(paper, was.paper)) (papers.put(paper), todo.delete(id), (changed = true));
      } else if (paper) {
        count("settle", "conflict");
        const [p, ...others] = merge(was?.paper ?? undefined, now, paper);
        put(t, sameWork(p, now) ? now : stamped(p), ...others);
        changed = true;
      }
    }
    const { life = 0 } = (await ask<Synced | undefined>(synced.get(""))) ?? {};
    synced.put({ id: "", version: reply.cursor, life });
    return changed;
  });
  if (changed) (refresh(), tellAll());
}
/** The account was brought back from a copy: what is here is offered to it as if it had never heard of it, so that both are kept. */
export const anew = (life: number) =>
  work(async (t) => {
    const [papers, todo, synced] = STORES.map((s) => t.objectStore(s));
    synced.clear();
    synced.put({ id: "", version: 0, life });
    for (const id of await ask(papers.getAllKeys())) todo.put({ id });
  });
export const owes = async () => (await ask((await open()).transaction("todo").objectStore("todo").count())) > 0;

// ── Coming and going ──────────────────────────────────────────────────────────────────────────

/** From here on this browser works for that reader, or for nobody. Every window starts again; the caller does so for its own. */
export async function become(r: Reader | null, forget = false) {
  leave();
  await joinUp();
  if (r) localStorage.setItem(WHO, JSON.stringify(r));
  else localStorage.removeItem(WHO);
  channel?.postMessage("reader");
  if (!forget || !reader) return;
  forgetDone(reader);
  forgetLeft(reader);
  // What is safe in the account is not left behind for the next person at this computer.
  opened?.close();
  await new Promise<void>((yes) => {
    const d = indexedDB.deleteDatabase(nameFor(reader));
    d.onsuccess = d.onerror = () => yes();
    // Another window is still closing it; the browser goes on by itself.
    d.onblocked = () => yes();
  });
}
/** Empties this browser of what the account had, when the account has been emptied. */
export async function empty() {
  await work(async (t) => {
    STORES.forEach((s) => t.objectStore(s).clear());
    forgetDone(reader);
    forgetLeft(reader);
  });
}

/** What was written in this browser by nobody in particular, before signing in. */
export async function before(): Promise<Paper[]> {
  if (!reader) return [];
  const db = await connect(NOBODY, false);
  const papers = await work(async (t) => {
    // What was answered then may not have become a record yet.
    for (const p of joinDone(atHand(null), await doneIn(t), VERSION).store) t.objectStore("papers").put(p);
    return ask<Paper[]>(t.objectStore("papers").getAll());
  }, db);
  db.close();
  return papers.map(upgrade).filter(isWorth);
}
/** Moves it into the account: first it is stored there, then it is taken away here. */
export async function moveIn(papers: Paper[]) {
  await restore(papers);
  const db = await connect(NOBODY, false);
  await work(async (t) => {
    for (const p of papers) {
      const now = await ask<Paper | undefined>(t.objectStore("papers").get(p.id));
      if (now?.changed === p.changed) t.objectStore("papers").delete(p.id);
    }
    forgetDone(null);
  }, db);
  db.close();
}
