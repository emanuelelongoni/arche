// A local process must opt in explicitly, before its first request. No HTTP inspection endpoint.
import { aggregate, operations } from "./aggregate.ts";
import { attach } from "./probe.ts";

export function observeServer() {
  const local = aggregate(process.env.NODE_ENV === "production" ? "built" : "dev");
  const stop = attach(({ operation, outcome, ms, size, phase }) => {
    const route = ["search", "index", "model"].includes(operation) ? "search" : "mcp";
    local.add({ route, operation, outcome, ms, size, phase });
  }, { first: new Set(operations) });
  return { snapshot: local.snapshot, stop };
}
