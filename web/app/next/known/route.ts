import { placing } from "../../../lib/next";

/** What a page needs to tell which readings this reader has, set when the site is built. The same for everybody. */
export const dynamic = "force-static";

export const GET = () => Response.json(placing());
