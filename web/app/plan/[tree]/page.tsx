import type { Metadata } from "next";
import Link from "next/link";
import { notFound } from "next/navigation";
import { Header } from "../../../components/Mark";
import { shelves } from "../../../lib/chapters";
import { plan } from "../../../lib/inquiries";
import { inline } from "../../../lib/render";
import { subjects, written } from "../../../lib/treatises";

type Props = { params: Promise<{ tree: string }> };

export const dynamicParams = false;
export const generateStaticParams = () => plan().trees.map((t) => ({ tree: t.id }));

const find = async (params: Props["params"]) => {
  const { tree } = await params;
  return plan().trees.find((t) => t.id === tree);
};

export async function generateMetadata({ params }: Props): Promise<Metadata> {
  return { title: (await find(params))?.title ?? "Not found" };
}

/** One tree: its treatises, and the inquiries of each. */
export default async function TreePage({ params }: Props) {
  const t = await find(params);
  if (!t) notFound();
  const shelf = [...shelves().values()].find((s) => s.tree === t.id);
  return (
    <>
      <Header>
        <nav className="crumbs" aria-label="Where you are">
          <Link href="/plan">The whole plan</Link>
        </nav>
      </Header>
      <main className="page">
        <header className="page__head" style={{ marginBottom: 40 }}>
          <h1 className="t-h1">{t.title}</h1>
          <p className="draft">A draft. What has no name of its own yet is an outline.</p>
        </header>
        {subjects().has(t.id) && (
          <p>
            <Link href={`/subject/${t.id}`} className="next" prefetch={false}>
              Read its history: {subjects().get(t.id)!.question}
            </Link>
          </p>
        )}
        {shelf && (
          <p>
            <Link href={`/library/${shelf.name}`}>The statements in the order of chapters</Link>
          </p>
        )}
        {t.treatises.map((s) => (
          <section key={s.id} id={s.id} className="links">
            <h2 dangerouslySetInnerHTML={{ __html: inline(s.title) }} />
            <p className="why" dangerouslySetInnerHTML={{ __html: inline(s.about) }} />
            {written(s.id) && (
              <p>
                <Link href={`/treatise/${written(s.id)!.name}`} className="next" prefetch={false}>
                  Read the treatise: {written(s.id)!.question}
                </Link>
              </p>
            )}
            <ul className="rows">
              {s.inquiries.map((q) => (
                <li key={q.id} id={q.id}>
                  <Link href={`/inquiry/${q.id}`} className={q.designed || q.chapters.length ? "next" : undefined} prefetch={false} dangerouslySetInnerHTML={{ __html: inline(q.question) }} />
                  {q.title && <span className="tag">{q.title}</span>}
                </li>
              ))}
            </ul>
          </section>
        ))}
      </main>
    </>
  );
}
