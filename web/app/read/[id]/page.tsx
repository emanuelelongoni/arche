import type { Metadata } from "next";
import Link from "next/link";
import { notFound } from "next/navigation";
import { AtomBlock } from "../../../components/Atom";
import { Check } from "../../../components/Check";
import { GatheredAtoms } from "../../../components/Gathered";
import { Html } from "../../../components/Html";
import { Header } from "../../../components/Mark";
import { MemberLink, mapText } from "../../../components/Members";
import { blocksOf, developments } from "../../../lib/developments";
import { gathered, nextOf, placeOf, type Member } from "../../../lib/inquiries";
import { inline, labelHtml, plainText } from "../../../lib/render";
import { hasAtom } from "../../../lib/repo";

type Props = { params: Promise<{ id: string }> };

export const generateStaticParams = () => [...developments().keys(), ...gathered().keys()].map((id) => ({ id }));

export async function generateMetadata({ params }: Props): Promise<Metadata> {
  const { id } = await params;
  const plan = gathered().get(id);
  return { title: developments().get(id)?.title ?? (plan ? plainText(plan.title) : "Not found") };
}

function Row({ m, lead }: { m: Member; lead?: boolean }) {
  return (
    <li>
      <MemberLink m={m} lead={lead} />
    </li>
  );
}

export default async function Read({ params }: Props) {
  const { id } = await params;
  const dev = developments().get(id);
  const plan = gathered().get(id);
  if (!dev && !plan) notFound();
  const place = placeOf(id);
  const next = place && nextOf(place.inquiry, place.member.handle);
  const back = `/?at=${id}`;
  const assumes = dev?.assumes.map((a) => a.atom) ?? plan!.assumes;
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
          {plan && <span className="atom__kind">Gathered, not written</span>}
          <h1 className="t-h1" dangerouslySetInnerHTML={{ __html: inline(dev?.title ?? plan!.title) }} />
          <p className="page__lead" dangerouslySetInnerHTML={{ __html: inline(dev?.purpose ?? mapText(place!.inquiry, plan!.purpose)) }} />
          {plan && (
            <p className="unwritten">
              This development is not written yet. Below are the {plan.shows.length} atoms from the library that it will be built from, each after those it needs; the text that will lead from one to the next is still to come.
              {plan.missing > 0 && ` The plan also asks for ${plan.missing} ${plan.missing === 1 ? "atom that does" : "atoms that do"} not exist yet.`}
            </p>
          )}
          <p className="draft">
            {plan ? "The plan and the atoms are drafts, not yet accepted by the owner of the library." : dev!.status === "draft" ? "A draft, not yet accepted by the owner of the library." : `Status: ${dev!.status}.`}
            {place && place.member.role !== "spine" && ` A ${place.member.role} of the inquiry, off its spine.`}
          </p>
          {assumes.length > 0 && (
            <p className="assumes">
              <b>It assumes</b>{" "}
              {assumes.map((a, i) => (
                <span key={a}>
                  {i > 0 && "; "}
                  {hasAtom(a) ? <Link href={`/atom/${a}`} prefetch={false} dangerouslySetInnerHTML={{ __html: labelHtml(a) }} /> : a}
                </span>
              ))}
              .
            </p>
          )}
        </header>
        {plan && <GatheredAtoms dev={plan} />}
        {dev && <article>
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
        </article>}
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
