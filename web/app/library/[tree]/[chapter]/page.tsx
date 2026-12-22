import type { Metadata } from "next";
import Link from "next/link";
import { notFound } from "next/navigation";
import { AtomRows } from "../../../../components/Atom";
import { Header } from "../../../../components/Mark";
import { titleOf } from "../../../../components/Members";
import { chapterName, entryName, shelves, type Entry } from "../../../../lib/chapters";
import { developments } from "../../../../lib/developments";
import { inquiries, pageOf } from "../../../../lib/inquiries";
import { inline } from "../../../../lib/render";
import { loadAtom } from "../../../../lib/repo";

type Props = { params: Promise<{ tree: string; chapter: string }> };

export const dynamicParams = false;
export const generateStaticParams = () => [...shelves().values()].flatMap((s) => s.chapters.map((c) => ({ tree: s.tree, chapter: c.key })));

const find = async (params: Props["params"]) => {
  const { tree, chapter } = await params;
  const shelf = shelves().get(tree);
  const at = shelf?.chapters.findIndex((c) => c.key === chapter) ?? -1;
  return shelf && at >= 0 ? { shelf, at, chapter: shelf.chapters[at] } : null;
};

export async function generateMetadata({ params }: Props): Promise<Metadata> {
  const f = await find(params);
  return { title: f ? `${f.chapter.title} · ${f.shelf.title}` : "Not found" };
}

/** Proofs, witnesses and solutions stand on the page of the atom they belong to; one named alone keeps its row. */
function mainAtoms(e: Entry): string[] {
  return e.atoms.filter((id) => {
    const a = loadAtom(id);
    const on = a?.proves ?? a?.refutes ?? a?.solves;
    return !on || !e.atoms.includes(on);
  });
}

export default async function ChapterPage({ params }: Props) {
  const f = await find(params);
  if (!f) notFound();
  const { shelf, at, chapter } = f;
  const members = inquiries().flatMap((q) => q.members.flatMap((m) => (pageOf(m) ? [{ m, page: pageOf(m)!, shows: new Set(m.gathered?.shows ?? developments().get(m.dev!)?.shows) }] : [])));
  const beside = [shelf.chapters[at - 1], shelf.chapters[at + 1]];
  return (
    <>
      <Header home={`/?in=${shelf.tree}`}>
        <nav className="crumbs" aria-label="Where you are">
          <Link href={`/?in=${shelf.tree}`} className="crumbs__last">
            Back to the plant
          </Link>
          <i aria-hidden="true" className="crumbs__last" />
          <Link href={`/library/${shelf.tree}`}>{shelf.title} by chapter</Link>
        </nav>
      </Header>
      <main className="page">
        <header className="page__head" style={{ marginBottom: 40 }}>
          <span className="atom__kind">{chapterName(chapter)}</span>
          <h1 className="t-h1">{chapter.title}</h1>
          <p className="draft">{shelf.order} All of it is a draft, not yet accepted by the owner of the library.</p>
        </header>
        {chapter.entries.map((e) => {
          const used = members.flatMap(({ m, page, shows }) => {
            const first = e.atoms.find((a) => shows.has(a));
            return first ? [{ m, href: `/read/${page}#${first}` }] : [];
          });
          return (
            <section key={e.id} id={e.id} className="entry" data-kind={e.kind}>
              <p className="atom__kind">{entryName(e.kind)}</p>
              <p className="entry__about" dangerouslySetInnerHTML={{ __html: inline(e.about) }} />
              <AtomRows ids={mainAtoms(e)} kinds />
              {used.length > 0 && (
                <p className="entry__used">
                  {used.map(({ m, href }, i) => (
                    <span key={href}>
                      {i === 0 ? "In " : "; "}
                      <Link href={href} prefetch={false} dangerouslySetInnerHTML={{ __html: titleOf(m) }} />
                      {m.gathered && " (gathered)"}
                    </span>
                  ))}
                </p>
              )}
            </section>
          );
        })}
        <nav className="onward" aria-label="Other chapters">
          <ul className="rows">
            {beside.map(
              (c, i) =>
                c && (
                  <li key={c.key}>
                    <Link href={`/library/${shelf.tree}/${c.key}`} prefetch={false}>
                      {c.title}
                    </Link>
                    <span className="tag">{i ? "next" : "before"}</span>
                  </li>
                ),
            )}
          </ul>
        </nav>
      </main>
    </>
  );
}
