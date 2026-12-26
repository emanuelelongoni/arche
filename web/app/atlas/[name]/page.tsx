import type { Metadata } from "next";
import { notFound } from "next/navigation";
import { Moving } from "../../../components/Moving";
import { turnNames, turns } from "../../../lib/treatises";
import "../../treatise/treatise.css";

type Props = { params: Promise<{ name: string }> };

export const dynamicParams = false;
export const generateStaticParams = () => turnNames().map((name) => ({ name }));

export async function generateMetadata({ params }: Props): Promise<Metadata> {
  const t = turns().get((await params).name);
  return t ? { title: t.title, description: t.question } : { title: "Not found" };
}

/** A turn of the atlas: one question put to all subjects, beside one scene. */
export default async function TurnPage({ params }: Props) {
  const t = turns().get((await params).name);
  if (!t) notFound();
  return <Moving t={t} kind="turn" />;
}
