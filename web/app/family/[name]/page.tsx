import type { Metadata } from "next";
import Link from "next/link";
import { AtomRows } from "../../../components/Atom";
import { Header } from "../../../components/Mark";
import { inline } from "../../../lib/render";
import { familyIds, loadAtom } from "../../../lib/repo";
import { familyTitle, membersOf, subjects } from "../../../lib/subjects";

type Props = { params: Promise<{ name: string }> };

export const dynamicParams = false;
export const generateStaticParams = () => [...familyIds().keys()].map((name) => ({ name }));

export async function generateMetadata({ params }: Props): Promise<Metadata> {
  return { title: familyTitle((await params).name) };
}

const gist = (id: string) => {
  const g = loadAtom(id)?.gist;
  return g ? inline(g).replace(/<\/?a\b[^>]*>/g, "") : undefined;
};

export default async function FamilyPage({ params }: Props) {
  const { name } = await params;
  const subject = subjects().find((s) => s.families.some((f) => f.name === name))!;
  const { main, examples, falseClaims, problems } = membersOf(name);
  const back = `/library#${subject.key}`;
  const others = [
    { title: "Examples", ids: examples },
    { title: "False claims", ids: falseClaims },
    { title: "Exercises", ids: problems },
  ].filter((o) => o.ids.length);
  return (
    <>
      <Header>
        <nav className="crumbs" aria-label="Where you are">
          <Link href={back}>{subject.title}</Link>
        </nav>
      </Header>
      <main className="page">
        <header className="page__head" style={{ marginBottom: 40 }}>
          <h1 className="t-h1">{familyTitle(name)}</h1>
          <p className="draft">These texts are drafts.</p>
        </header>
        {main.length > 0 && <AtomRows ids={main} gist={gist} kinds />}
        {others.map((o) => (
          <details key={o.title} className="more" open={!main.length}>
            <summary>{o.title}</summary>
            <AtomRows ids={o.ids} gist={gist} />
          </details>
        ))}
      </main>
    </>
  );
}
