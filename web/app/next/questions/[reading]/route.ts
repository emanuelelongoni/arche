import { questionsOf, readingsAsked } from "../../../../lib/next";

/** The questions of one reading for the placement, set when the site is built. The keys are in them, as in every drill. */
export const dynamic = "force-static";
export const dynamicParams = false;
export const generateStaticParams = () => readingsAsked().map((reading) => ({ reading }));

export async function GET(_: Request, { params }: { params: Promise<{ reading: string }> }) {
  return Response.json(questionsOf((await params).reading));
}
