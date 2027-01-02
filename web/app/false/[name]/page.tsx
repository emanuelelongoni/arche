import type { Metadata } from "next";
import Link from "next/link";
import { AtomRows } from "../../../components/Atom";
import { Header } from "../../../components/Mark";
import { Turns } from "../../../components/Turns";
import { claimPages, type FamilyOfClaims } from "../../../lib/falsePages";
import { inline, labelHtml } from "../../../lib/render";
import { loadAtom } from "../../../lib/repo";

type Props = { params: Promise<{ name: string }> };

export const dynamicParams = false;
export const generateStaticParams = () => [...claimPages().keys()].map((name) => ({ name }));

export async function generateMetadata({ params }: Props): Promise<Metadata> {
  return { title: `False claims: ${claimPages().get((await params).name)!.title}` };
}

const gist = (id: string) => {
  const g = loadAtom(id)?.gist;
  return g ? inline(g).replace(/<\/?a\b[^>]*>/g, "") : undefined;
};

function Theorems({ of }: { of: FamilyOfClaims["theorems"] }) {
  return (
    <ul className="cues">
      {of.map(({ id, turns }) => (
        <li key={id}>
          <div>
            <Link href={`/atom/${id}`} prefetch={false} dangerouslySetInnerHTML={{ __html: labelHtml(id) }} />
            <small dangerouslySetInnerHTML={{ __html: gist(id) ?? "" }} />
          </div>
          <Turns turns={turns} />
        </li>
      ))}
    </ul>
  );
}

export default async function FalseClaimsOf({ params }: Props) {
  const page = claimPages().get((await params).name)!;
  const theorems = page.families.flatMap((f) => f.theorems);
  const others = page.families.filter((f) => f.others.length);
  return (
    <>
      <Header>
        <nav className="crumbs" aria-label="Where you are">
          <Link href={page.of ? `/false/${page.of.name}` : "/false"}>{page.of ? `False claims: ${page.of.title}` : "False claims"}</Link>
        </nav>
      </Header>
      <main className="page page--techniques">
        <header className="page__head">
          <h1 className="t-h1">{page.title}</h1>
          <p className="draft">These texts are drafts.</p>
        </header>
        {page.parts.length > 0 && (
          <nav className="subjects" aria-label="Families">
            {page.parts.map((p) => (
              <Link key={p.name} href={`/false/${p.name}`} prefetch={false}>
                {p.title}
              </Link>
            ))}
          </nav>
        )}
        {theorems.length > 0 && (
          <section className="situation">
            <h2 className="t-h2">True, and no longer true</h2>
            <p>A theorem, and beside it what is false when it is turned round, or when one of its assumptions is left out or exchanged.</p>
            <Theorems of={theorems} />
          </section>
        )}
        {others.length > 0 && (
          <section className="situation">
            <h2 className="t-h2">{theorems.length ? "Others that sound right" : "Sounds right, and is false"}</h2>
            {others.length === 1 ? (
              <AtomRows ids={others[0].others} gist={gist} />
            ) : (
              others.map((f) => (
                <details key={f.name} className="more">
                  <summary>{f.title}</summary>
                  <AtomRows ids={f.others} gist={gist} />
                </details>
              ))
            )}
          </section>
        )}
      </main>
    </>
  );
}
