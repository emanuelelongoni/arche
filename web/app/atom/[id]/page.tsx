import type { Metadata } from "next";
import Link from "next/link";
import { notFound } from "next/navigation";
import { AtomBlock, AtomRows, Lean } from "../../../components/Atom";
import { Html } from "../../../components/Html";
import { Header } from "../../../components/Mark";
import { chapterName, entriesOf } from "../../../lib/chapters";
import { shownIn } from "../../../lib/developments";
import { gathered } from "../../../lib/inquiries";
import { atomBody, inline, isUntitled, labelHtml, plainTitle } from "../../../lib/render";
import { hasAtom, incoming, kindName, loadAtom } from "../../../lib/repo";

type Props = { params: Promise<{ id: string }> };

// Rendered when asked for: there are more than 21,000.
export const dynamic = "force-dynamic";

export async function generateMetadata({ params }: Props): Promise<Metadata> {
  const { id } = await params;
  return { title: hasAtom(id) ? plainTitle(id) : "Not found" };
}

const gistOf = (id: string) => {
  const g = loadAtom(id)?.gist;
  return g ? inline(g).replace(/<\/?a\b[^>]*>/g, "") : undefined;
};

function Links({ title, ids, kinds }: { title: string; ids: string[]; kinds?: boolean }) {
  if (!ids.length) return null;
  const first = ids.length > 14 ? 10 : ids.length;
  return (
    <section className="links">
      <h2>{title}</h2>
      <AtomRows ids={ids.slice(0, first)} gist={gistOf} kinds={kinds} />
      {first < ids.length && (
        <details>
          <summary>{ids.length - first} more</summary>
          <AtomRows ids={ids.slice(first)} kinds={kinds} />
        </details>
      )}
    </section>
  );
}

function Folded({ title, ids, open }: { title: string; ids: string[]; open?: boolean }) {
  if (!ids.length) return null;
  return (
    <section className="links">
      <h2>{title}</h2>
      {ids.map((id) => {
        const a = loadAtom(id);
        if (!a) return null;
        const block = <AtomBlock id={id} kind={a.kind} html={atomBody(a.body)} lean={a.lean} />;
        return open ? (
          <div key={id}>{block}</div>
        ) : (
          <details key={id}>
            <summary dangerouslySetInnerHTML={{ __html: a.kind === "solution" ? "Show it" : labelHtml(id) }} />
            {block}
          </details>
        );
      })}
    </section>
  );
}

export default async function AtomPage({ params }: Props) {
  const { id } = await params;
  const a = loadAtom(id);
  if (!a) notFound();
  const near = incoming(id);
  const devs = shownIn(id);
  const plans = [...gathered().values()].filter((d) => d.shows.includes(id));
  const inPlant = devs.length + plans.length > 0;
  const places = entriesOf(id);
  const requires = (a.requires ?? []).flatMap((r) => (r && hasAtom(r.atom) ? [r.atom] : []));
  const parent = a.proves ?? a.refutes ?? a.solves;
  return (
    <>
      <Header home={inPlant ? `/?at=${id}` : "/"}>
        <nav className="crumbs" aria-label="Where you are">
          <Link href={inPlant ? `/?at=${id}` : "/"}>Back to the plant</Link>
        </nav>
      </Header>
      <main className="page">
        <header className="page__head" style={{ marginBottom: 40 }}>
          <span className="atom__kind">{kindName(a.kind)}</span>
          <h1 className="t-h1" dangerouslySetInnerHTML={{ __html: labelHtml(id) }} />
          {a.gist && <p className="page__lead" dangerouslySetInnerHTML={{ __html: inline(a.gist) }} />}
          <p className="draft">
            {a.status === "draft" ? "A draft, not yet accepted by the owner of the library." : `Status: ${a.status}.`} <code>{id}</code>
          </p>
          {parent && hasAtom(parent) && (
            <p className="assumes">
              <b>{a.proves ? "It proves" : a.refutes ? "It refutes" : "It solves"}</b> <Link href={`/atom/${parent}`} prefetch={false} dangerouslySetInnerHTML={{ __html: labelHtml(parent) }} />
            </p>
          )}
        </header>
        <Html className="atom__body" html={atomBody(a.body)} />
        <Lean lean={a.lean} />
        <Folded title={near.proofs.length > 1 ? "Proofs" : "Proof"} ids={near.proofs} />
        <Folded title="Solution" ids={near.solutions} />
        <Folded title={near.witnesses.length > 1 ? "Witnesses" : "Witness"} ids={near.witnesses} open />
        <Links title="Examples" ids={near.examples} />
        <Links title="False claims nearby" ids={near.falseClaims} />
        <Links title="Problems" ids={near.problems} />
        <Links title="What it requires" ids={[...new Set(requires)]} kinds />
        {devs.length > 0 && (
          <section className="links">
            <h2>Shown in</h2>
            <ul className="rows">
              {devs.map((d) => (
                <li key={d.id}>
                  <Link href={`/read/${d.id}#${id}`} prefetch={false}>
                    {d.title}
                  </Link>
                </li>
              ))}
            </ul>
          </section>
        )}
        {plans.length > 0 && (
          <section className="links">
            <h2>Gathered for</h2>
            <ul className="rows">
              {plans.map((d) => (
                <li key={d.id}>
                  <Link href={`/read/${d.id}#${id}`} prefetch={false} dangerouslySetInnerHTML={{ __html: inline(d.title) }} />
                  <span className="tag">not written yet</span>
                </li>
              ))}
            </ul>
          </section>
        )}
        {places.length > 0 && (
          <section className="links">
            <h2>By chapter</h2>
            <ul className="rows">
              {places.map(({ shelf, chapter, entry }) => (
                <li key={entry.id}>
                  <Link href={`/library/${shelf.tree}/${chapter.key}#${entry.id}`} prefetch={false}>
                    {shelf.title}, {chapterName(chapter).toLowerCase()}: {chapter.title}
                  </Link>
                  <small dangerouslySetInnerHTML={{ __html: inline(entry.about) }} />
                </li>
              ))}
            </ul>
          </section>
        )}
        {isUntitled(id) && a.kind !== "problem" && a.kind !== "solution" && <p className="draft" style={{ marginTop: 40 }}>This atom has no title yet; it is named here by its first words.</p>}
      </main>
    </>
  );
}
