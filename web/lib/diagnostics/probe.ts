// The only part needed on a normal visit. No storage, clock read or allocation per disabled probe.
import type { Operation, Outcome, Phase } from "./aggregate.ts";

type Sink = (op: Operation, outcome: Outcome, ms?: number, size?: number, phase?: Phase) => void | Promise<void>;
interface Local { sink: Sink; seen?: Set<Operation> }
// The Node preload and Next route can be in separate bundles. Browser probes stay module-local.
const state: { __archeObserver?: Local } = typeof window === "undefined" ? globalThis as typeof state : {};

export function attach(sink: Sink, server = false) {
  const local = { sink, seen: server ? new Set<Operation>() : undefined };
  state.__archeObserver = local;
  return () => { if (state.__archeObserver === local) delete state.__archeObserver; };
}

export function count(op: Operation, outcome: Outcome, ms?: number, size?: number, phase?: Phase) {
  try {
    state.__archeObserver?.sink(op, outcome, ms, size, phase)?.catch(() => {});
  } catch { /* Diagnostics must not become a study failure. */ }
}

export function begin(op: Operation, phase?: Phase) {
  try {
    const current = state.__archeObserver;
    if (!current) return;
    if (current.seen && !phase) {
      phase = current.seen.has(op) ? "reused" : "first";
      current.seen.add(op);
    }
    const at = performance.now();
    let closed = false;
    count(op, "start", undefined, undefined, phase);
    return (outcome: Outcome, size?: number) => {
      try {
        if (closed || state.__archeObserver !== current) return;
        closed = true;
        count(op, outcome, performance.now() - at, size, phase);
      } catch { /* A missing clock loses a sample. */ }
    };
  } catch { return; }
}

export function failure(e: unknown): Outcome {
  try {
    const name = (e as { name?: unknown } | null)?.name;
    if (name === "TimeoutError") return "timeout";
    if (name === "AbortError") return "cancelled";
  } catch { /* A thrown value can itself throw on access. */ }
  return "failed";
}
