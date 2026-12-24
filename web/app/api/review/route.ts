import type { ReviewReply } from "../../../lib/study/review";

/** The place of the reviewing AI. Nothing is sent anywhere until it is connected. */
export function POST() {
  return Response.json({ status: "not-connected" } satisfies ReviewReply, { status: 501 });
}
