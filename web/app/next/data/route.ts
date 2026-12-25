import { nextData } from "../../../lib/next";

/** Everything `/next` knows of the readings, set when the site is built and fetched once: too much to stand in the page. */
export const dynamic = "force-static";

export const GET = () => Response.json(nextData());
