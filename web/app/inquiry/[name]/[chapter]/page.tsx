import type { Metadata } from "next";
import Link from "next/link";
import { notFound } from "next/navigation";
import type { CSSProperties } from "react";
import { Recall } from "../../../../components/Ask";
import { Html } from "../../../../components/Html";
import { ReadingBar } from "../../../../components/study/ReadingBar";
import { Header } from "../../../../components/Mark";
import { Piece } from "../../../../components/Piece";
import { Answer } from "../../../../components/study/Answer";
import { written, type View } from "../../../../lib/written";
import { inquiries } from "../../../../lib/inquiries";
import "../../inquiry.css";

type Props = { params: Promise<{ name: string; chapter: string }> };

export const dynamicParams = false;
export const generateStaticParams = () => inquiries().flatMap((q) => q.chapters.map((_, i) => ({ name: q.name, chapter: `${i + 1}` })));

export async function generateMetadata({ params }: Props): Promise<Metadata> {
  const { name, chapter } = await params;
  const q = written(name);
  const c = q?.chapters[+chapter - 1];
  return { title: q && c ? `${c.plain}, ${q.plain}` : "Not found" };
}

function Part({ b, inquiry }: { b: View; inquiry: string }) {
  switch (b.type) {
    case "text":
      return <Html html={b.html} />;
    case "h2":
      return <h2 id={b.id} dangerouslySetInnerHTML={{ __html: b.html }} />;
    case "piece":
      return <Piece inquiry={inquiry} name={b.name} />;
    case "law":
      return (
        <section className="inq__law">
          <h3 dangerouslySetInnerHTML={{ __html: b.title }} />
          <Html html={b.html} />
        </section>
      );
    case "read":
      return (
        <aside className="inq__read">
          <span>A reading</span>
          <h3 dangerouslySetInnerHTML={{ __html: b.title }} />
          <Html html={b.html} />
        </aside>
      );
    case "try":
      return (
        <section className="inq__task" id={b.name}>
          <Html html={b.html} />
          <Answer id={b.id} title={b.title} signs={b.signs} size="short" name="notes" />
          {b.more.map((p, i) => (
            <details key={i}>
              <summary>{p.label}</summary>
              <Html html={p.html} />
            </details>
          ))}
        </section>
      );
    case "answer":
      return (
        <section className="inq__answer">
          <Html className="inq__ask" html={b.html} />
          {b.before.map((e) => (
            <Recall key={e.id} {...e} />
          ))}
          <Answer id={b.id} title={b.title} signs={b.signs} size="short" name="answer now" unfolded />
        </section>
      );
    case "ours":
      return (
        <section className="inq__task">
          <details>
            <summary>Compare with our answer</summary>
            <Html html={b.html} />
          </details>
        </section>
      );
    case "found":
      return (
        <section className="inq__found">
          <h2 id="in-hand">What you have in hand</h2>
          <Html html={b.html} />
        </section>
      );
  }
}

/** One chapter of an inquiry. */
export default async function ChapterPage({ params }: Props) {
  const { name, chapter } = await params;
  const q = written(name);
  const n = +chapter;
  const c = q?.chapters[n - 1];
  if (!q || !c) notFound();
  const home = `/inquiry/${name}`;
  const next = q.chapters[n];
  return (
    <div className="inq" style={{ "--you": q.colour } as CSSProperties}>
      <Header account map={`/map?in=${name}`}>
        <nav className="crumbs" aria-label="Where you are">
          <Link href={home}>{q.plain}</Link>
        </nav>
      </Header>
      <main className="inq__page" key={n}>
        <header className="inq__head">
          <details className="inq__where">
            <summary>
              Chapter {n} of {q.chapters.length}, in draft
            </summary>
            <ol>
              {q.chapters.map((d, i) => (
                <li key={i}>
                  <Link href={`${home}/${i + 1}`} prefetch={false} aria-current={i === n - 1 ? "page" : undefined} dangerouslySetInnerHTML={{ __html: d.title }} />
                </li>
              ))}
            </ol>
          </details>
          <h1 dangerouslySetInnerHTML={{ __html: c.title }} />
          <p className="inq__ask" dangerouslySetInnerHTML={{ __html: c.ask }} />
        </header>
        <div className="inq__body">
          {c.blocks.map((b, i) => (
            <Part key={i} b={b} inquiry={name} />
          ))}
        </div>
        <ReadingBar />
        <nav className="inq__on" aria-label="The way on">
          <Link href={next ? `${home}/${n + 1}` : home} prefetch={false}>
            <span>{next ? "Next chapter" : "Back to"}</span>
            <b dangerouslySetInnerHTML={{ __html: next ? next.title : q.plain }} />
            <i dangerouslySetInnerHTML={{ __html: next ? next.ask : q.question }} />
          </Link>
        </nav>
      </main>
    </div>
  );
}
