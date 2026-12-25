import { families, familyOf } from "../../../lib/drills";

/** The words and the cases of a family of drills. Written when the site is built; the page draws a case itself. */
export const dynamic = "force-static";
export const dynamicParams = false;
export const generateStaticParams = () => families().map((family) => ({ family }));

export async function GET(_: Request, { params }: { params: Promise<{ family: string }> }) {
  return Response.json(familyOf((await params).family));
}
