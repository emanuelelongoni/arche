import type { Metadata } from "next";
import { notFound } from "next/navigation";
import { Moving } from "../../../components/Moving";
import { subjectNames, subjects } from "../../../lib/treatises";
import "../../treatise/treatise.css";

type Props = { params: Promise<{ name: string }> };

export const dynamicParams = false;
export const generateStaticParams = () => subjectNames().map((name) => ({ name }));

export async function generateMetadata({ params }: Props): Promise<Metadata> {
  const t = subjects().get((await params).name);
  return t ? { title: t.title, description: t.question } : { title: "Not found" };
}

/** A subject: its history beside one scene, then its neighbours, then its parts. */
export default async function SubjectPage({ params }: Props) {
  const t = subjects().get((await params).name);
  if (!t) notFound();
  return <Moving t={t} kind="subject" />;
}
