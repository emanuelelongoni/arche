import type { Metadata } from "next";
import Link from "next/link";
import { notFound } from "next/navigation";
import { Header } from "../../../../components/Mark";
import { TimedPaper } from "../../../../components/study/TimedPaper";
import { inquiry } from "../../../../lib/inquiries";
import { practiceOf, practices } from "../../../../lib/problems";

type Props = { params: Promise<{ name: string }> };

export const dynamicParams = false;
export const generateStaticParams = () => practices().map((name) => ({ name }));
export const metadata: Metadata = { title: "A paper" };

export default async function PaperPage({ params }: Props) {
  const { name } = await params;
  const p = practiceOf(name);
  if (!p || !inquiry(name)) notFound();
  return (
    <>
      <Header map={`/map?in=${name}`} />
      <main className="page page--reading" id="top">
        <header className="page__head">
          <nav className="crumbs" aria-label="Where you are">
            <Link href={`/practice/${name}`}>All of it together</Link>
          </nav>
          <h1 className="t-h1">A paper of {p.paper.minutes} minutes</h1>
        </header>
        <TimedPaper of={name} title="Paper" paper={p.paper} />
      </main>
    </>
  );
}
