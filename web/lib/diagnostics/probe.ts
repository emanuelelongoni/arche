// No storage, clock read or sample allocation per disabled probe.
import type { Operation, Outcome, Phase, Point, Route } from "./aggregate.ts";

type Sample = Pick<Point, "operation" | "outcome" | "ms" | "size" | "phase"> & { route?: Route };
type Sink = (sample: Sample) => void | Promise<void>;
interface Options { first?: Set<Operation>; route?: () => Route }
type Local = Options & { sink: Sink };
// The Node preload and Next route can be in separate bundles. Browser probes stay module-local.
const state: { __archeObserver?: Local } = typeof window === "undefined" ? globalThis as typeof state : {};

/** What happens before the observer has loaded. A few samples are enough: more would mean that it never came. */
const MOST = 64;
let held: Sample[] | undefined;
export function hold(route: () => Route) {
  const kept: Sample[] = (held = []);
  state.__archeObserver = { sink: (s) => { if (kept.length < MOST) kept.push(s); }, route };
}
/** Nothing will come for what was held. */
export function drop() {
  if (held) delete state.__archeObserver;
  held = undefined;
}

export function attach(sink: Sink, options: Options = {}) {
  const early = held;
  held = undefined;
  // The same object as before, so that what began while it was held can still end.
  const local: Local = early && state.__archeObserver ? Object.assign(state.__archeObserver, { sink }, options) : { sink, ...options };
  state.__archeObserver = local;
  for (const s of early ?? []) try { sink(s)?.catch(() => {}); } catch {}
  return () => { if (state.__archeObserver === local) delete state.__archeObserver; };
}

export function count(op: Operation, outcome: Outcome, ms?: number, size?: number, phase?: Phase, route?: Route) {
  try {
    state.__archeObserver?.sink({ operation: op, outcome, ms, size, phase, route })?.catch(() => {});
  } catch { /* Diagnostics must not become a study failure. */ }
}

export function begin(op: Operation) {
  try {
    const current = state.__archeObserver;
    if (!current) return;
    // Only delete from a fixed vocabulary. Never retain a caller-supplied key.
    const phase = current.first && (current.first.delete(op) ? "first" : "reused");
    const route = current.route?.();
    const at = performance.now();
    let closed = false;
    count(op, "start", undefined, undefined, phase, route);
    return (outcome: Outcome, size?: number) => {
      try {
        if (closed || state.__archeObserver !== current) return;
        closed = true;
        count(op, outcome, performance.now() - at, size, phase, route);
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
