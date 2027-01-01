import { formal } from "../../../lib/lean";

/** The formal statement behind a certificate, for whoever opens it: most readers do not, so no page carries it. */
export function GET(request: Request) {
  const q = new URL(request.url).searchParams;
  const found = formal(q.get("name") ?? "", q.get("path") ?? "");
  return Response.json(found ?? { why: "missing" }, { status: found ? 200 : 404 });
}
