import { whys } from "../../../lib/crown/data";

export const dynamic = "force-static";

/** Why one inquiry leads to another. The first page asks for it when an inquiry is chosen. */
export const GET = () => Response.json(whys());
