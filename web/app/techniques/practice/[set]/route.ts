import { exerciseSets } from "../../../../lib/techniques";

/** Six theorems to look at before their proofs, made when the site is built. */
export const dynamic = "force-static";
export const dynamicParams = false;
export const generateStaticParams = () => exerciseSets().map((_, i) => ({ set: String(i + 1) }));

export async function GET(_: Request, { params }: { params: Promise<{ set: string }> }) {
  return Response.json(exerciseSets()[Number((await params).set) - 1]);
}
