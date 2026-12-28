import { door } from "../../../../lib/account/assistants";

export const dynamic = "force-dynamic";

/** Tells an assistant where a reader signs in: RFC 9728. */
const answer = (request: Request) => door()?.handleMetadataRequest(request) ?? new Response("Not found", { status: 404 });
export { answer as GET, answer as OPTIONS };
