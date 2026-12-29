import type { Metadata } from "next";
import Link from "next/link";
import { notFound } from "next/navigation";
import { ReadingBar } from "../../../components/study/ReadingBar";
import { Header } from "../../../components/Mark";
import { Reading } from "../../../components/Reading";
import { Veil } from "../../../components/Veil";
import { Way } from "../../../components/Way";
import { readingOf } from "../../../lib/developments";
import { guide, guideNames } from "../../../lib/guides";
import { inline } from "../../../lib/render";

type Props = { params: Promise<{ name: string }> };

export const dynamicParams = false;
export const generateStaticParams = () => guideNames().map((name) => ({ name }));

export async function generateMetadata({ params }: Props): Promise<Metadata> {
  return { title: guide((await params).name)?.title ?? "Not found" };
}

export default async function GuidePage({ params }: Props) {
  const g = guide((await params).name);
  if (!g) notFound();
  const { blocks, sections } = readingOf(g);
  const others = guideNames().filter((n) => n !== g.name).map((n) => guide(n)!);
  return (
    <>
      <Header account />
      <Way title={inline(g.title)} parts={sections} />
      <main className="page page--reading" id="top">
        <header className="page__head">
          <h1 className="t-h1" dangerouslySetInnerHTML={{ __html: inline(g.title) }} />
        </header>
        <Veil />
        <Reading blocks={blocks} id={g.id} />
        <ReadingBar />
        {others.length > 0 && (
          <nav className="onward" aria-label="Other guides">
            <h2>Another way of working</h2>
            <ul className="rows">
              {others.map((o) => (
                <li key={o.name}>
                  <Link href={`/guide/${o.name}`} prefetch={false} dangerouslySetInnerHTML={{ __html: inline(o.title) }} />
                </li>
              ))}
            </ul>
          </nav>
        )}
        <footer className="colophon">
          <p>{g.status === "draft" ? "This page is a draft." : `Status: ${g.status}.`}</p>
        </footer>
      </main>
    </>
  );
}
