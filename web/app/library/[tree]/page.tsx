import type { Metadata } from "next";
import Link from "next/link";
import { notFound } from "next/navigation";
import { Header } from "../../../components/Mark";
import { shelves } from "../../../lib/chapters";

type Props = { params: Promise<{ tree: string }> };

export const dynamicParams = false;
export const generateStaticParams = () => [...shelves().keys()].map((tree) => ({ tree }));

export async function generateMetadata({ params }: Props): Promise<Metadata> {
  const shelf = shelves().get((await params).tree);
  return { title: shelf ? `${shelf.title} by subject` : "Not found" };
}

export default async function ShelfPage({ params }: Props) {
  const shelf = shelves().get((await params).tree);
  if (!shelf) notFound();
  return (
    <>
      <Header map={`/map?in=${shelf.tree}`}>
        <nav className="crumbs" aria-label="Where you are">
          <Link href={`/plan/${shelf.tree}`}>All of {shelf.title.toLowerCase()}</Link>
        </nav>
      </Header>
      <main className="page">
        <header className="page__head" style={{ marginBottom: 40 }}>
          <h1 className="t-h1">{shelf.title}</h1>
          <p className="draft">These texts are drafts.</p>
        </header>
        <ul className="rows chapters">
          {shelf.chapters.map((c) => {
            return (
              <li key={c.key}>
                <Link href={`/library/${shelf.name}/${c.key}`} className="next" prefetch={false}>
                  {c.title}
                </Link>
              </li>
            );
          })}
        </ul>
      </main>
    </>
  );
}
