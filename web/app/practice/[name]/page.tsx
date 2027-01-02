import type { Metadata } from "next";
import Link from "next/link";
import { notFound } from "next/navigation";
import { Html } from "../../../components/Html";
import { Header } from "../../../components/Mark";
import { Answer } from "../../../components/study/Answer";
import { FirstMoves } from "../../../components/study/FirstMoves";
import "../../../components/study/practice.css";
import { inquiry } from "../../../lib/inquiries";
import { practiceOf, practices } from "../../../lib/problems";
import { inline, plainText } from "../../../lib/render";
import { signsIn } from "../../../lib/study/words";

type Props = { params: Promise<{ name: string }> };

export const dynamicParams = false;
export const generateStaticParams = () => practices().map((name) => ({ name }));

export async function generateMetadata({ params }: Props): Promise<Metadata> {
  const q = inquiry((await params).name);
  return { title: q ? `${plainText(q.title)} All of it together` : "Not found" };
}

export default async function PracticePage({ params }: Props) {
  const { name } = await params;
  const q = inquiry(name);
  const p = practiceOf(name);
  if (!q || !p) notFound();
  return (
    <>
      <Header map={`/map?in=${name}`} />
      <main className="page page--reading" id="top">
        <header className="page__head">
          <nav className="crumbs" aria-label="Where you are">
            <Link href={`/inquiry/${name}`} dangerouslySetInnerHTML={{ __html: inline(q.title) }} />
          </nav>
          <h1 className="t-h1">All of it together</h1>
          <p className="draft">A draft. Nobody has reviewed it from outside.</p>
        </header>
        <div className="prose">
          <p>At the end of a reading you know which tool is meant. Here nothing tells you. The questions come from the whole path, in no order.</p>
        </div>
        <section id="moves">
          <h2>First moves</h2>
          <p className="prose">Do not solve these. Say only what you would try first, and why.</p>
          <FirstMoves moves={p.moves} />
        </section>
        <section id="review">
          <h2>Review</h2>
          <p className="prose">Whoever has worked through the path should be able to solve most of these.</p>
          {p.review.map((r) => (
            <section key={r.id} className="question">
              <h3 dangerouslySetInnerHTML={{ __html: r.title }} />
              <Html html={r.ask} />
              <Answer id={r.id} title={plainText(r.title)} signs={signsIn(r.source)} name="answer" />
              <details className="solution">
                <summary>Compare with one good answer</summary>
                <Html html={r.answer} />
                <p className="practice__from">
                  It goes back to{" "}
                  {r.back.map((b, i) => (
                    <span key={b.href}>
                      {i > 0 && " and "}
                      <Link href={b.href} prefetch={false} dangerouslySetInnerHTML={{ __html: b.title }} />
                    </span>
                  ))}
                </p>
              </details>
            </section>
          ))}
        </section>
        <section id="problems">
          <h2>Problems</h2>
          <p className="prose">Nobody tells you how to begin. You are not expected to solve all of them, and none of them at the first try.</p>
          <ol className="tasks">
            {p.challenge.map((c) => (
              <li key={c.id}>
                <Link href={c.href} prefetch={false} dangerouslySetInnerHTML={{ __html: c.title }} />
              </li>
            ))}
          </ol>
        </section>
        <section id="paper">
          <h2>A paper of {p.paper.minutes} minutes</h2>
          <p className="prose">For a day at least a week after the last reading.</p>
          <p className="practice__acts">
            <Link className="btn" href={`/practice/${name}/paper`} prefetch={false}>
              To the paper
            </Link>
          </p>
        </section>
      </main>
    </>
  );
}
