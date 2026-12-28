import { endingOf } from "../../../../lib/ending";

/** The end of the way to one entry of the library. Worked out when somebody chooses it, and kept until the next deployment. */
export async function GET(_: Request, { params }: { params: Promise<{ id: string }> }) {
  const ending = endingOf((await params).id);
  return ending ? Response.json(ending) : Response.json({ error: "There is no such entry." }, { status: 404 });
}
