"use client";
// Keeps what is written in this browser and what the account holds the same. A moment after something
// is written it is sent; when a window comes back into view, and now and then while it is in use, it
// asks what other devices have written. Without a connection everything waits here.
import { useSyncExternalStore } from "react";
import { begin, count, failure } from "../diagnostics/probe";
import { VERSION } from "../study/backup";
import { anew, onOwed, owed, owes, reader, settle } from "../study/store";
import type { Question, Reply } from "./papers";

/**
 * "ahead": something here is not sent yet. "away": no answer, tried again later. "signin": the session
 * has ended. "full": no room. "old": this page is older than the site. "bad": a record is not accepted.
 */
export type State = "start" | "same" | "ahead" | "away" | "signin" | "full" | "old" | "bad";
let state: State = "start";
const users = new Set<() => void>();
const say = (s: State) => {
  if (s === state) return;
  state = s;
  users.forEach((f) => f());
};
export const useSync = () => useSyncExternalStore((f) => (users.add(f), () => void users.delete(f)), () => state, () => "start" as State);

const packed = async (q: Question) => new Response(new Blob([JSON.stringify(q)]).stream().pipeThrough(new CompressionStream("gzip"))).blob();
const unpacked = async (r: Response) => (await new Response(r.body!.pipeThrough(new DecompressionStream("gzip"))).json()) as Reply;

function problem(e: unknown) {
  const why = failure(e);
  try { if (why === "failed" && !navigator.onLine) return "offline"; } catch {}
  return why;
}

async function round(): Promise<State> {
  const refused = new Set<string>();
  let again = false;
  for (;;) {
    const { since, life, send } = await owed(refused);
    // A poll sends no edits and cannot be an acknowledgement. There is no enqueue timestamp:
    // measure the oldest last edit in this batch, excluding tombstones, only when observing.
    const ack = send.length ? begin("ack") : undefined;
    if (ack) {
      try {
        const oldest = Math.min(...send.map((s) => s.paper?.changed ?? Infinity));
        const age = Date.now() - oldest;
        count("age", age >= 0 ? "ok" : "unknown", age);
      } catch { count("age", "unknown"); }
    }
    let r: Response;
    try {
      r = await fetch("/api/papers", { method: "POST", body: await packed({ reader: reader!.id, form: VERSION, since, life, send }), headers: { "content-type": "application/octet-stream" }, signal: AbortSignal.timeout(60_000) });
    } catch (e) {
      ack?.(problem(e));
      throw e;
    }
    if (!r.ok) {
      ack?.(r.status === 408 || r.status === 504 ? "timeout" : r.status >= 500 ? "failed" : "refused");
      const { why, life } = (await r.json().catch(() => ({}))) as { why?: string; life?: number };
      if (why === "life" && !again) {
        again = true;
        count("sync", "retry");
        await anew(life!);
        continue;
      }
      if (r.status === 413 && why !== "full" && send.length === 1) {
        // One page too large to go through at all; the others still can.
        refused.add(send[0].id);
        continue;
      }
      return why === "signin" || why === "reader" ? "signin" : why === "full" || why === "old" ? why : "away";
    }
    let reply: Reply;
    try {
      reply = await unpacked(r);
    } catch (e) {
      ack?.(problem(e));
      throw e;
    }
    if (ack) {
      try {
        const accepted = reply.taken.length;
        ack(accepted ? "ok" : reply.bad.length ? "refused" : "unknown", accepted);
      } catch { ack("unknown"); }
    }
    await settle(send, reply);
    reply.bad.forEach((id) => {
      refused.add(id);
      count("settle", "refused");
    });
    if (!send.length && !reply.more) return refused.size ? "bad" : (await owes()) ? "ahead" : "same";
  }
}

let running: Promise<void> | null = null;
let again = false;
/** Goes through once, and once more if something was written meanwhile. Two windows take turns. */
export function sync(): Promise<void> {
  if (!reader) return Promise.resolve();
  if (running) return (again = true), running;
  return (running = (async () => {
    try {
      do {
        again = false;
        const once = () => {
          const end = begin("sync");
          if (!end) return round().catch((): State => "away");
          const retry = state !== "start" && state !== "same" && state !== "ahead";
          if (retry) count("sync", "retry");
          return round().then((next) => {
            end(next === "same" ? (retry ? "recovered" : "ok") : next === "ahead" ? "unknown" : next === "away" ? "failed" : next === "signin" || next === "old" ? "cancelled" : "refused");
            return next;
          }, (e): State => { end(problem(e)); return "away"; });
        };
        say(navigator.locks ? await navigator.locks.request("arche-sync", once) : await once());
      } while (again && (state === "ahead" || state === "same"));
    } finally {
      running = null;
    }
  })());
}
export const stateNow = () => state;

let started = false;
/** Begins, once, in every window. For someone who is not signed in it does nothing at all. */
export function start() {
  if (started || !reader) return;
  started = true;
  let wait = 0;
  let used = Date.now();
  onOwed(() => {
    if (state === "same") say("ahead");
    clearTimeout(wait);
    // A page that goes away has no time to wait.
    if (document.visibilityState === "hidden") return void sync();
    wait = window.setTimeout(() => void sync(), 1500);
  });
  for (const e of ["pointerdown", "keydown"]) addEventListener(e, () => (used = Date.now()), { capture: true, passive: true });
  addEventListener("online", () => void sync());
  addEventListener("focus", () => void sync());
  document.addEventListener("visibilitychange", () => document.visibilityState === "visible" && ((used = Date.now()), void sync()));
  setInterval(() => document.visibilityState === "visible" && Date.now() - used < 600_000 && void sync(), 30_000);
  void sync();
}
