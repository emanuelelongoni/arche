// This is the entire vocabulary, including at the runtime boundary. Never spread a caller's object.
const routes = ["home", "way", "next", "reading", "other", "mcp", "search"] as const;
const builds = ["dev", "built", "test"] as const;
const devices = ["small", "large", "unknown"] as const;
const networks = ["slow", "fast", "offline", "unknown"] as const;
const tools = ["find", "read", "connections", "answer_key", "my_study", "keep_note"] as const;
export type Tool = typeof tools[number];
export const operations = Object.freeze([
  "session", "readable", "controls", "LCP", "INP", "CLS", "javascript", "rejection", "boundary", "connection", "navigation",
  "save", "progress", "load", "placement", "pending", "age", "sync", "ack", "settle", "recovery",
  "request", ...tools, "lookup", "index", "model", "search",
] as const);
const outcomes = [
  "start", "ok", "failed", "cancelled", "timeout", "unknown", "unsupported", "offline", "fallback", "retry", "recovered",
  "likely-fallback", "conflict", "refused", "empty", "packed", "rebuilt", "skipped",
] as const;
const phases = ["first", "reused", "none"] as const;

export type Route = typeof routes[number];
export type Operation = typeof operations[number];
export type Outcome = typeof outcomes[number];
export type Phase = typeof phases[number];
export interface Point {
  route: Route;
  operation: Operation;
  outcome: Outcome;
  ms?: number;
  size?: number;
  phase?: Phase;
  device?: typeof devices[number];
  network?: typeof networks[number];
}

export const times = [10, 50, 100, 200, 500, 1000, 2500, 4000, 8000, 15000, 30000, 60000, 300000, 3600000];
const sizes = [0, 1, 5, 10, 50, 100, 200];
export const shifts = [0, 0.1, 0.25];
export function bucket(n: number | undefined, limits: number[], unit = "") {
  if (n === undefined || !Number.isFinite(n) || n < 0) return "unknown";
  const upper = limits.find((limit) => n <= limit);
  return upper === undefined ? ">" + limits.at(-1) + unit : "<=" + upper + unit;
}

type Cell = Omit<Point, "ms" | "size"> & { build: typeof builds[number]; duration: string; size: string; n: number };
export interface Snapshot {
  cells: Cell[];
  dropped: number;
}

/** Reserved boundary for a future decision. No implementation, connection or flush path. */
export interface Transport {
  send(summary: Snapshot): Promise<void>;
}

export function aggregate(build: typeof builds[number]) {
  const cells = new Map<string, Cell>();
  let dropped = 0;
  function add({ route, operation, outcome, ms, size, phase = "none", device = "unknown", network = "unknown" }: Point) {
    if (!builds.includes(build) || !routes.includes(route) || !operations.includes(operation) || !outcomes.includes(outcome)
        || !phases.includes(phase) || !devices.includes(device) || !networks.includes(network)) return;
    const cell = {
      build, route, operation, outcome, phase, device, network,
      duration: bucket(ms, times, "ms"), size: bucket(size, operation === "CLS" ? shifts : sizes),
    };
    const key = JSON.stringify(cell);
    const old = cells.get(key);
    if (old) old.n++;
    else if (cells.size < 256) cells.set(key, { ...cell, n: 1 });
    else dropped++;
  }
  return { add, snapshot: (): Snapshot => ({ cells: Array.from(cells.values(), (c) => ({ ...c })), dropped }) };
}
