import type { Metadata } from "next";
import { notFound } from "next/navigation";
import { Moving } from "../../../components/Moving";
import { arcNames, arcs } from "../../../lib/treatises";
import "../../treatise/treatise.css";

type Props = { params: Promise<{ name: string }> };

export const dynamicParams = false;
export const generateStaticParams = () => arcNames().map((name) => ({ name }));

export async function generateMetadata({ params }: Props): Promise<Metadata> {
  const t = arcs().get((await params).name);
  return t ? { title: t.title, description: t.question } : { title: "Not found" };
}

/** An arc: one idea carried through several subjects, each with its own colour, beside one scene. */
export default async function ArcPage({ params }: Props) {
  const t = arcs().get((await params).name);
  if (!t) notFound();
  return <Moving t={t} kind="arc" />;
}
