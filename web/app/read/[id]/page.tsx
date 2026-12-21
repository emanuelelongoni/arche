import type { Metadata } from "next";
import Link from "next/link";
import { notFound } from "next/navigation";
import { AtomBlock } from "../../../components/Atom";
import { Check } from "../../../components/Check";
import { Html } from "../../../components/Html";
import { Header } from "../../../components/Mark";
import { blocksOf, developments } from "../../../lib/developments";
import { nextOf, placeOf, type Member } from "../../../lib/inquiries";
import { inline, labelHtml } from "../../../lib/render";
import { hasAtom } from "../../../lib/repo";

type Props = { params: Promise<{ id: string }> };

export const generateStaticParams = () => [...developments().keys()].map((id) => ({ id }));

export async function generateMetadata({ params }: Props): Promise<Metadata> {
  return { title: developments().get((await params).id)?.title ?? "Not found" };
}

function Row({ m, lead }: { m: Member; lead?: boolean }) {
  const d = m.dev ? developments().get(m.dev) : undefined;
  return (
    <li>
      {d ? (
        <Link href={`/read/${d.id}`} className={lead ? "next" : undefined}>
          {d.title}
        </Link>
      ) : (
        <>
          <span className="quiet" dangerouslySetInnerHTML={{ __html: inline(m.question) }} />
          <span className="tag">planned, not written</span>
        </>
      )}
    </li>
  );
}

export default async function Read({ params }: Props) {
  const dev = developments().get((await params).id);
  if (!dev) notFound();
  const place = placeOf(dev.id);
  const next = place && nextOf(place.inquiry, place.member.handle);
  const back = `/?at=${dev.id}`;
  return (
    <>
      <Header home={back}>
        <nav className="crumbs" aria-label="Where you are">
          <Link href={back}>Back to the plant</Link>
          {place && (
            <>
              <i aria-hidden="true" className="crumbs__last" />
              <Link href={`/inquiry/${place.inquiry.name}`} className="crumbs__last">
                {place.inquiry.title}
              </Link>
            </>
          )}
        </nav>
      </Header>
      <main className="page">
        <header className="page__head">
          <h1 className="t-h1">{dev.title}</h1>
          <p className="page__lead" dangerouslySetInnerHTML={{ __html: inline(dev.purpose) }} />
          <p className="draft">
            {dev.status === "draft" ? "A draft, not yet accepted by the owner of the library." : `Status: ${dev.status}.`}
            {place && place.member.role !== "spine" && ` A ${place.member.role} of the inquiry, off its spine.`}
          </p>
          {dev.assumes.length > 0 && (
            <p className="assumes">
              <b>It assumes</b>{" "}
              {dev.assumes.map((a, i) => (
                <span key={a.atom}>
                  {i > 0 && "; "}
                  {hasAtom(a.atom) ? <Link href={`/atom/${a.atom}`} prefetch={false} dangerouslySetInnerHTML={{ __html: labelHtml(a.atom) }} /> : a.atom}
                </span>
              ))}
              .
            </p>
          )}
        </header>
        <article>
          {blocksOf(dev).map((b, i) => {
            if (b.type === "prose") return <Html key={i} className="prose" html={b.html} />;
            if (b.type === "check") return <Check key={i} check={b.check} />;
            if (b.type === "missing")
              return (
                <p key={i} className="draft">
                  Something the text shows here, {b.what}, is not in the library at present.
                </p>
              );
            return (
              <AtomBlock key={i} id={b.id} kind={b.kind} html={b.html} lean={b.lean}>
                {b.solution && (
                  <details>
                    <summary>Solution</summary>
                    <Html className="atom__body" html={b.solution} />
                  </details>
                )}
              </AtomBlock>
            );
          })}
        </article>
        {next && (
          <nav className="onward" aria-label="Where to go from here">
            {next.spine.length > 0 && (
              <>
                <h2>{next.spine.length > 1 ? "Next on the spine, either way" : "Next on the spine"}</h2>
                <ul className="rows">
                  {next.spine.map((m) => (
                    <Row key={m.handle} m={m} lead />
                  ))}
                </ul>
              </>
            )}
            {next.side.length > 0 && (
              <>
                <h2>Leaving from here</h2>
                <ul className="rows">
                  {next.side.map((m) => (
                    <Row key={m.handle} m={m} />
                  ))}
                </ul>
              </>
            )}
            {!next.spine.length && !next.side.length && <h2>Nothing leaves from here yet</h2>}
            <p className="draft" style={{ marginTop: 28 }}>
              <Link href={back}>Back to the plant, at this development</Link>
            </p>
          </nav>
        )}
      </main>
    </>
  );
}
