import { viewData } from "../../../../lib/views/data";
import { viewNames, type ViewName } from "../../../../lib/views/types";

export const dynamic = "force-static";
export const dynamicParams = false;
export const generateStaticParams = () => viewNames.map((view) => ({ view }));

export async function GET(_: Request, { params }: { params: Promise<{ view: string }> }) {
  return Response.json(viewData((await params).view as ViewName));
}
