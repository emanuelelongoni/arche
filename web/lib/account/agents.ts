import "server-only";
// Claude, when it works on the editors' comments (docs/agents/editorial.md). It has no account. A key says who it is,
// and the key opens app/api/editorial/work and nothing else.
import { timingSafeEqual } from "node:crypto";

/** Whether the request carries the key of the setting EDITORIAL_KEY (SETUP.md). Without the setting nobody does. */
export function agent(request: Request): boolean {
  const key = process.env.EDITORIAL_KEY;
  if (!key || key.length < 32) return false;
  const [a, b] = [request.headers.get("authorization") ?? "", `Bearer ${key}`].map((s) => Buffer.from(s));
  return a.length === b.length && timingSafeEqual(a, b);
}
