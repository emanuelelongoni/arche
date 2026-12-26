import type { Metadata } from "next";
import { notFound } from "next/navigation";
import { Moving } from "../../../components/Moving";
import { treatiseNames, treatises } from "../../../lib/treatises";
import "../treatise.css";

type Props = { params: Promise<{ name: string }> };

export const dynamicParams = false;
export const generateStaticParams = () => treatiseNames().map((name) => ({ name }));

export async function generateMetadata({ params }: Props): Promise<Metadata> {
  const t = treatises().get((await params).name);
  return t ? { title: t.title, description: t.question } : { title: "Not found" };
}

/** A treatise: one argument, beside one scene that the text moves. */
export default async function TreatisePage({ params }: Props) {
  const t = treatises().get((await params).name);
  if (!t) notFound();
  return <Moving t={t} kind="treatise" />;
}
