import { mistakes } from "../../../lib/drills";
import { mistakeOf } from "../../../lib/mistakes";

/** What a page shows after a wrong answer that fits a mistake of library/mistakes. Written when the site is built. */
export const dynamic = "force-static";
export const dynamicParams = false;
export const generateStaticParams = () => mistakes().map(({ id }) => ({ id }));

export async function GET(_: Request, { params }: { params: Promise<{ id: string }> }) {
  return Response.json(mistakeOf((await params).id));
}
