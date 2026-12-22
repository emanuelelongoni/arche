import type { Metadata } from "next";
import Link from "next/link";
import { notFound } from "next/navigation";
import { Header } from "../../../components/Mark";
import { chapterName, shelves } from "../../../lib/chapters";

type Props = { params: Promise<{ tree: string }> };

export const dynamicParams = false;
export const generateStaticParams = () => [...shelves().keys()].map((tree) => ({ tree }));

export async function generateMetadata({ params }: Props): Promise<Metadata> {
  const shelf = shelves().get((await params).tree);
  return { title: shelf ? `${shelf.title} by chapter` : "Not found" };
}

export default async function ShelfPage({ params }: Props) {
  const shelf = shelves().get((await params).tree);
  if (!shelf) notFound();
  const all = new Set(shelf.chapters.flatMap((c) => c.entries.flatMap((e) => e.atoms)));
  return (
    <>
      <Header home={`/?in=${shelf.tree}`}>
        <nav className="crumbs" aria-label="Where you are">
          <Link href={`/?in=${shelf.tree}`}>Back to the plant</Link>
        </nav>
      </Header>
      <main className="page">
        <header className="page__head" style={{ marginBottom: 40 }}>
          <span className="atom__kind">The library by chapter</span>
          <h1 className="t-h1">{shelf.title}</h1>
          <p className="page__lead">
            {all.size.toLocaleString("en-GB")} atoms in {shelf.chapters.length} chapters. The tree holds only the atoms that a development uses or will use; the chapters hold many more. Some atoms on this subject are in neither, and are reached only from the pages of other atoms, if at all.
          </p>
          <p className="draft">{shelf.order} All of it is a draft, not yet accepted by the owner of the library.</p>
        </header>
        <ul className="rows chapters">
          {shelf.chapters.map((c) => {
            const exercises = c.entries.filter((e) => e.kind === "exercise").length;
            return (
              <li key={c.key}>
                <span className="atom__kind">{chapterName(c)}</span>
                <Link href={`/library/${shelf.tree}/${c.key}`} className="next" prefetch={false}>
                  {c.title}
                </Link>
                <small>
                  {c.entries.length} entries{exercises > 0 && `, ${exercises} of them exercises`}
                </small>
              </li>
            );
          })}
        </ul>
      </main>
    </>
  );
}
